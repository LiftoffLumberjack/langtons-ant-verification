# SPDX-License-Identifier: MIT
"""Build the two static PDF attachments from the supplement's manifest.

For the 11-page Quartz PDF from typeset.swift only. Requires Python 3.9+.
No external services, downloads, launch actions, embedded scripts or forms.
"""
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import re
import sys
import zlib


def collect(root):
    # Include exactly the listed files and the manifest. Refuse stale hashes.
    items = {'SHA256SUMS': (root/'SHA256SUMS').read_bytes()}
    for row in items['SHA256SUMS'].decode().splitlines():
        digest, name = row.split('  ', 1)
        path = (root/name).resolve()
        if root not in path.parents or name in items or name != path.relative_to(root).as_posix():
            raise ValueError('Unexpected file name in manifest')
        data = path.read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError('Review changes and update manifests before rebuilding: ' + name)
        items[name] = data
    stream = BytesIO()
    with ZipFile(stream, 'w', compression=ZIP_DEFLATED) as z:
        for name, data in sorted(items.items()):
            meta = ZipInfo('Reproduction/' + name, (2026, 12, 26, 0, 0, 0))
            meta.create_system = 3
            meta.external_attr = (0o100755 if name.endswith('.sh') else 0o100644) << 16
            z.writestr(meta, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    return {'Ant-Supplement.zip': stream.getvalue(), 'EverySquare.lean': items['formal/EverySquare.lean']}


def attach(data, files):
    # Preserve the existing Quartz page tree and info. Append one new revision
    # with an embedded-files name tree. The original file contains no attachments.
    footer = re.search(rb'trailer\s*<<\s*/Size (\d+) /Root (\d+) 0 R /Info (\d+) 0 R /ID\s*\[\s*<([a-fA-F0-9]+)>\s*<[a-fA-F0-9]+>\s*\]\s*>>\s*startxref\s*(\d+)\s*%%EOF\s*$', data)
    if not footer:
        raise ValueError('Unsupported Quartz PDF trailer')
    size, root, info, ident, previous = footer.groups()
    catalog = re.search(rb'\n'+root+rb' 0 obj\s*<< /Type /Catalog /Pages (\d+) 0 R >>\s*endobj', data)
    if not catalog or data[int(previous):][:4]!=b'xref':
        raise ValueError('Unexpected Quartz catalog or cross-reference')
    dest = bytearray(data+b'\n')
    offsets = []
    def add(body):
        num = int(size) + len(offsets)
        offsets.append(len(dest))
        dest.extend(b'%d 0 obj\n'%num + body + b'\nendobj\n')
        return num
    pairs = []
    for filename, raw in sorted(files.items()):
        key = filename.encode('ascii')
        mime = b'application#2Fzip' if filename.endswith('.zip') else b'text#2Fplain'
        zipped = zlib.compress(raw, 9)
        e = add(b'<< /Type /EmbeddedFile /Subtype /'+mime+b' /Filter /FlateDecode /Length %d /Params << /Size %d >> >>\nstream\n'%(len(zipped),len(raw))+zipped+b'\nendstream')
        f = add(b'<< /Type /Filespec /F (%s) /UF (%s) /EF << /F %d 0 R /UF %d 0 R >> >>'%(key,key,e,e))
        pairs.append(b'(%s) %d 0 R'%(key,f))
    tree = add(b'<< /Names [ '+b' '.join(pairs)+b' ] >>')
    newroot = add(b'<< /Type /Catalog /Version /1.7 /Pages '+catalog.group(1)+b' 0 R /Names << /EmbeddedFiles %d 0 R >> >>'%tree)
    xref = len(dest)
    dest.extend(b'xref\n%d %d\n'%(int(size),len(offsets)))
    for off in offsets:
        dest.extend(b'%010d 00000 n \n'%off)
    revision = sha256(dest).hexdigest()[:32].encode('ascii')
    dest.extend(b'trailer\n<< /Size %d /Root %d 0 R /Info %s 0 R /Prev %s /ID [<%s> <%s>] >>\nstartxref\n%d\n%%%%EOF\n'%(newroot+1,newroot,info,previous,ident,revision,xref))
    return bytes(dest)


if __name__ == '__main__':
    src, out = map(Path, sys.argv[1:])
    files = collect(Path(__file__).resolve().parents[1])
    pdf = attach(src.read_bytes(), files)
    out.mkdir(exist_ok=True, parents=True)
    (out / 'Langtons-Ant-Diderot.pdf').write_bytes(pdf)
    (out / 'Ant-Supplement.zip').write_bytes(files['Ant-Supplement.zip'])
    print('Created PDF and matching supplement in', out)
