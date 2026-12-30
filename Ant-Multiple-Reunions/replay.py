"""Re-run the underlying one-square checks, then verify every new table."""
from common import *
import hashlib,subprocess
import separate,mixed,population,group

def main():
    for line in (BASE/'SHA256SUMS').read_text().splitlines():
        digest,path=line.split('  ')
        assert hashlib.sha256((BASE/path).read_bytes()).hexdigest()==digest
    if sys.argv[1:]==[]:
        print('Replaying the bundled one-square certificate',flush=True)
        subprocess.run([sys.executable,'-B','-u','replay.py'],check=True,cwd=BASE)
    elif sys.argv[1:]==['--tables-only']:
        print('Assuming the certified one-square input tables.')
    else:
        raise SystemExit('Use python3 -B replay.py [--tables-only]')
    separate.check()
    mixed.check()
    population.spectrum()
    group.test()
    print('All multiple-ant checks passed.')
if __name__=='__main__':
    main()
