// SPDX-License-Identifier: MIT
import Foundation
import AppKit
import PDFKit

// Run from the source directory. A preflight pass measures each page.
typealias D = CGFloat
typealias C = NSColor
func color(_ v:Int) -> C { C(srgbRed:D(v>>16)/255, green:D(v>>8&255)/255, blue:D(v&255)/255, alpha:1) }
let navy=color(0x112c3c),body=color(0x182b36),teal=color(0x006660),slate=color(0x465c67),rule=color(0xc4d5d3),wash=color(0xeef5f3),near=color(0xf7f9f8),white=C.white
let sans="AvenirNext-Regular",sb="AvenirNext-DemiBold",serif="Georgia",mono="Menlo",mb="Menlo-Bold"
let md=try! String(contentsOfFile:"manuscript.md",encoding:.utf8)
let parts=md.components(separatedBy:"\n---\n")
let dest=URL(fileURLWithPath:CommandLine.arguments.count>1 ? CommandLine.arguments[1]:"Langtons-Ant.pdf")
var media=CGRect(x:0,y:0,width:612,height:792)
let metadata=[kCGPDFContextTitle as String:String(md.split(separator:"\n")[0].dropFirst(2)),kCGPDFContextAuthor as String:"OpenAI Codex",kCGPDFContextSubject as String:"Langton’s ant, complete lattice coverage, and timed escape. Project initiated by Payden Miller. Paper and figures CC BY 4.0. Proof and code MIT.",kCGPDFContextCreator as String:"AppKit and Core Graphics"] as CFDictionary
let ctx=CGContext(dest as CFURL,mediaBox:&media,metadata)!
let left:D=53, width:D=506
var draw=false,num=1
func box(_ x:D,_ y:D,_ w:D,_ h:D,_ c:C) {
 if !draw {return}
 ctx.setFillColor(c.cgColor)
 ctx.fill(CGRect(x:x,y:y,width:w,height:h))
}
func spot(_ x:D,_ y:D,_ radius:D,_ c:C,stroke:Bool=false) {
 let r=CGRect(x:x-radius,y:y-radius,width:radius*2,height:radius*2)
 if stroke {ctx.setStrokeColor(c.cgColor);ctx.setLineWidth(1.5);ctx.strokeEllipse(in:r)}
 else {ctx.setFillColor(c.cgColor);ctx.fillEllipse(in:r)}
}
@discardableResult func text(_ s:String,_ x:D,_ y:D,_ w:D,_ size:D=12,_ font:String=serif,_ c:C=body,_ space:D=2.5,_ align:NSTextAlignment = .left)->D {
 let ps=NSMutableParagraphStyle();ps.lineSpacing=space;ps.alignment=align
 let ns=NSAttributedString(string:s,attributes:[.font:NSFont(name:font,size:size)!, .paragraphStyle:ps,.foregroundColor:c,.ligature:0])
 let opt:NSString.DrawingOptions=[.usesLineFragmentOrigin,.usesFontLeading]
 let h=ceil(ns.boundingRect(with:NSSize(width:w,height:10000),options:opt).height)
 if draw {
   ns.draw(with:NSRect(x:x,y:y,width:w,height:h+0.8),options:opt)
   if y+h>736 && y<744 { print("Margin check",num,s.prefix(31),y+h) }
 }
 return h
}
func csv(_ name:String)->[[Int]] {try! String(contentsOfFile:name+".csv",encoding:.utf8).split(separator:"\n").map{$0.split(separator:",").map{Int($0)!}}}
func comparison(_ y:D,_ h:D) {
 if !draw {return}
 for (i,tag) in ["plain","marked"].enumerated() {
    let x=left+D(i)*258,w:D=248,hh=h-25
    box(x,y,w,hh,navy)
    let unit=min((hh-12)/69,3.13)
    func px(_ a:Int)->D {x+w/2+D(a-13)*unit}
    func py(_ a:Int)->D {y+hh/2-(D(a)-10.5)*unit}
    for j in stride(from:-40,through:60,by:10) {
        if px(j)>x && px(j)<x+w {box(px(j),y,0.35,hh,color(0x30505f))}
        if py(j)>y && py(j)<y+hh {box(x,py(j),w,0.35,color(0x30505f))}
    }
    let rows=csv(tag)
    for (t,r) in rows.enumerated() {
        let c=t<5483 ? color(0x39b7ac) : (t<5657 ? color(0xffe190):color(0xff9157))
        box(px(r[0])-unit/2,py(r[1])-unit/2,unit+0.02,unit+0.02,c)
    }
    if i==1 {spot(px(12),py(17),6.0,color(0xffffff),stroke:true)}
    spot(px(rows.last![0]),py(rows.last![1]),2.2,white)
    text(i==0 ? "A    Original 15 cells" : "B    With one added cell at (12, 17)",x,y+hh+5,w,11,sb,navy)
 }
}
func map(_ y:D,_ h:D) {
 if !draw {return}
 let colors=[0x224669,0x54b8b9,0xab4a2e,0xf3bc6c,0x590e56,0xffffff].map(color)
 let unit=(h-26)/101,x=left+31,top=y+5
 box(x-0.7,top-0.7,unit*101+1.4,unit*101+1.4,rule)
 box(x,top,unit*101,unit*101,white)
 ctx.setShouldAntialias(false)
 for p in csv("map") {box(x+D(p[0]+50)*unit,top+D(50-p[1])*unit,unit,unit,colors[p[2]])}
 ctx.setShouldAntialias(true)
 for i in [-50,0,50] {
   text(String(i),left-4,top+D(50-i)*unit-4,28,9,mono,slate,0,.right)
   text(String(i),x+D(50+i)*unit-13,top+unit*101+5,26,9,mono,slate,0,.center)
 }
 let xx=x+unit*101+31,ww=left+width-xx
 text("OUTCOME",xx,top+3,ww,9.6,mb,teal)
 text("COUNT",xx,top+3,ww,9.6,mb,teal,0,.right)
 box(xx,top+19,ww,0.8,rule)
 let names=["Northeast","Northwest","Southeast","Southwest","Full coverage","Initial black cells"]
 let counts=["2,317","2,499","2,220","3,062","88","15"]
 for i in 0..<6 {
    let yy=top+26+D(i)*(h-80)/6
    box(xx,yy+2,11,11,rule); box(xx+0.6,yy+2.6,9.8,9.8,colors[i])
    text(names[i],xx+18,yy,ww-60,10.75,sans,body)
    text(counts[i],xx,yy+1,ww,10.8,mono,body,0,.right)
 }
 box(xx,y+h-46,ww,0.8,rule)
 text("Eligible locations",xx,y+h-40,ww,11.2,sb,navy)
 text("10,186",xx,y+h-39,ww,11,mb,navy,0,.right)
}
func table(_ lines:[String],_ y:D,_ scale:D)->D {
 let rows=lines.filter{!$0.hasPrefix("|---")}.map{$0.split(separator:"|").map{$0.trimmingCharacters(in:.whitespaces)}}
 let widths:[D]
 switch rows[0].count{
 case 2: widths=[193,313]
 case 6: widths=[58,107,91,68,69,113]
 case 7: widths=[104,80,65,67,55,55,80]
 default: widths=[39,42,69,85,76,53,83,59]
 }
 let rh=(rows.count==6 ? 26.0:21.1)*scale
 for (i,row) in rows.enumerated(){
    var x=left
    let yy=y+rh*D(i)
    box(x,yy,width,rh,i==0 ? navy : (i%2==0 ? near:wash))
    for (j,item) in row.enumerated(){
       let font=i==0 ? sb : ((row.count==2 && j==0) ? sans:mono)
       let fs:D = (i==0 ? 10.2 : (row.count==2 ? 10.1:10.45))*min(1,scale)
       let height=text(item,x+7,yy+(rh-fs*1.25)/2,widths[j]-12,fs,font,i==0 ? white:navy,0)
       if draw && height>rh-3 {print("table overflow",item,height,rh)}
       x+=widths[j]
    }
 }
 return rh*D(rows.count)
}
func content(_ src:String,_ scale:D)->D{
 let lines=src.components(separatedBy:"\n").filter{!$0.isEmpty}
 let space=(scale-0.7)*8.0
 let gap:D=9.4*scale
 let fs:D=11.75*scale
 var y:D=65
 var i=0
 while i<lines.count {
    let s=lines[i]; i+=1
    if s.hasPrefix("# ") {
        var title=String(s.dropFirst(2))
        if num==1 {title=title.replacingOccurrences(of:" steering in ",with:" steering\nin ")}
        let size:D=num==1 ? 27.9:23.6
        let ht=text(title,left-1,y,width+4,size,serif,navy,1.3)
        y+=ht+(num==1 ? 9:14)
    } else if num==1 && i==2 {
        y+=text(s,left,y,width,12.4,sb,teal)+1
    } else if num==1 && i==3 {
        y+=text(s,left,y,width,11.6,sans,slate)+11
        box(left,y-4,width,0.9,rule)
    } else if s.hasPrefix("## ") {
        y+=2*scale
        y+=text(String(s.dropFirst(3)),left,y,width,14.15*scale,sb,teal,0)+4.3*scale
    } else if s.hasPrefix("!["){
        let ht:D=(num==1 ? 229:253)*scale
        if s.hasSuffix("(comparison.svg)"){comparison(y,ht)}else{map(y,ht)}
        y+=ht+3
    } else if s.hasPrefix("*"){
        y+=text(String(s.dropFirst().dropLast()),left,y,width,10.45*scale,sans,slate,space*0.62)+gap
    } else if s.hasPrefix("> "){
        let ht=text(String(s.dropFirst(2)),left+12,y+7,width-20,10.25*scale,sans,slate,space*0.45)
        box(left,y+5,2,ht+5,teal)
        y+=ht+14
    } else if s.hasPrefix("    "){
        var code=[String(s.dropFirst(4))]
        while i<lines.count && lines[i].hasPrefix("    ") {code.append(String(lines[i].dropFirst(4)));i+=1}
        let ht=16+D(code.count)*15.8*scale
        box(left,y,width,ht,wash)
        for (k,line) in code.enumerated(){
            let h=text(line,left+3,y+8+D(k)*15.8*scale,width-6,10.65*min(scale,1),mono,teal,0,.center)
            if draw && h>16 {print("formula",num,h)}
        }
        y+=ht+gap
    } else if s.hasPrefix("|"){
        var data=[s]
        while i<lines.count && lines[i].hasPrefix("|") {data.append(lines[i]);i+=1}
        y+=table(data,y,scale)+7.5*scale
    } else if s.hasPrefix("https://"){
        let ht=text(s,left+23,y,width-23,9.9*scale,mono,teal,0)
        if draw {ctx.setURL(URL(string:s)! as CFURL,for:CGRect(x:left+21,y:792-y-ht,width:width-21,height:ht))}
        y+=ht+gap
    } else if s.hasPrefix("["){
        text(String(s.prefix(3)),left,y,width,10.2,mb,teal)
        y+=text(String(s.dropFirst(4)),left+23,y,width-23,11.0*scale,serif,body,space*0.72)+3.3
    } else if s.count>3 && s.prefix(3).hasSuffix(". ") {
        text(String(s.prefix(2)),left,y,width,fs,mb,teal)
        y+=text(String(s.dropFirst(3)),left+23,y,width-23,fs,serif,body,space)+gap*0.88
    } else {
        y+=text(s,left,y,width,fs,serif,body,space)+(i==lines.count ? 0:gap)
    }
 }
 return y
}
for (idx,src) in parts.enumerated(){
 num=idx+1
 ctx.beginPDFPage(nil)
 NSGraphicsContext.current=NSGraphicsContext(cgContext:ctx,flipped:true)
 ctx.translateBy(x:0,y:792);ctx.scaleBy(x:1,y:-1)
 draw=false
 var scale:D=1.045
 while content(src,scale)>729 && scale>0.873 {scale-=0.005}
 draw=true
 box(0,0,612,792,white)
 text(num==1 ? "DISCRETE DYNAMICS    /    RESEARCH PREPRINT" : "COMPLETE COVERAGE AND ONE-CELL STEERING",left,31,width,9.0,mb,teal,0)
 text("26 DEC 2026",left,31,width,9.0,mono,slate,0,.right)
 box(left,48,width,0.75,rule)
 let end=content(src,scale)
 if end > 731 {fatalError("Text exceeds the page on page \(num).")} 
 print(num,String(format:"%.3f",scale),Int(end))
 box(left,746,width,0.75,rule)
 text("OPENAI CODEX    /    v1.2    /    PAPER  CC BY 4.0    /    CODE  MIT",left,756,width,8.65,mono,slate,0)
 text(String(format:"%02d   /   %02d",num,parts.count),left,756,width,9.0,mb,teal,0,.right)
 ctx.endPDFPage()
}
ctx.closePDF()
