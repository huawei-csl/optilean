#!/usr/bin/env python3
"""Create the README GIFs from the checked browser simulation, not imaginary traffic.

Dependencies: node, Pillow, ffmpeg, Inter/Poppins/DM Mono TTFs (OFL).
Run from repository root:
  node experiments/simulator/readme_trace.js > /tmp/optilean-trace.json
  python experiments/simulator/render_readme.py /tmp/optilean-trace.json
Set OPTILEAN_FONT_DIR to a folder containing the font subfolders, or point it
to a compatible installation of the named TTF files. GIFs go into assets/.
"""
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parents[2]
FONT = Path(os.environ.get("OPTILEAN_FONT_DIR", "/usr/share/fonts/truetype/artifacts"))
D = json.loads(Path(sys.argv[1]).read_text())
T = D["trace"]
BG="#051626"; SURFACE="#0b2135"; CARD="#102a40"; LINE="#264863"
INK="#e7eff6"; MUTED="#aabdce"; SUB="#84a3ba"; X="#6fb4ff"; W="#ffb24d"; Y="#46d944"
C={"xq":X,"xr":X,"wq":W,"wr":W,"yw":Y}
S=2
F={}
def font(n,role="body"):
    key=(n,role)
    if key not in F:
        p={"body":"inter/Inter_400Regular.ttf","bold":"inter/Inter_700Bold.ttf",
           "title":"poppins/Poppins_700Bold.ttf","mono":"dm-mono/DMMono_400Regular.ttf"}[role]
        F[key]=ImageFont.truetype(str(FONT/p),round(n*S))
    return F[key]

def color(v):
    if isinstance(v,tuple):return v
    return tuple(bytes.fromhex(v.lstrip("#")))
def blend(a,b,t):
    a,b=color(a),color(b)
    return tuple(round(x+(y-x)*t) for x,y in zip(a,b))
def xy(p):return tuple(round(v*S) for v in p)
def rr(d,b,r,fill,outline=None,width=1):
    d.rounded_rectangle(xy(b),radius=round(r*S),fill=fill,outline=outline,width=round(width*S))
def line(d,a,b,fill,width=1):
    d.line((xy(a),xy(b)),fill=fill,width=max(1,round(width*S)))
def dot(d,x,y,r,fill,outline=None,width=1):
    d.ellipse(xy((x-r,y-r,x+r,y+r)),fill=fill,outline=outline,width=max(1,round(width*S)))
def txt(d,x,y,text,n=20,role="body",fill=INK,anchor="la"):
    d.text(xy((x,y)),str(text),font=font(n,role),fill=fill,anchor=anchor)
def canvas(w,h):
    im=Image.new("RGB",(w*S,h*S),BG)
    return im,ImageDraw.Draw(im)
def fin(im,w,h):
    return im.resize((w,h),Image.Resampling.LANCZOS)
def arrow(d,a,b,fill,width=2,head=8):
    line(d,a,b,fill,width)
    dx,dy=b[0]-a[0],b[1]-a[1]; z=math.hypot(dx,dy)
    if z<1:return
    u,v=dx/z,dy/z
    d.polygon([xy(b),xy((b[0]-head*u+head*.5*v,b[1]-head*v-head*.5*u)),xy((b[0]-head*u-head*.5*v,b[1]-head*v+head*.5*u))],fill=fill)
def meter(d,b,p,fill):
    rr(d,b,4,LINE)
    x,y,z,w=b
    if p>0:rr(d,(x,y,x+max(2,(z-x)*min(p,1)),w),4,fill)
def header(d,section,title,subtitle):
    txt(d,39,29,section,15,"bold",Y)
    txt(d,39,56,title,34,"title")
    txt(d,40,103,subtitle,17,"body",MUTED)
def number(d,x,y,value,caption,fill=INK):
    txt(d,x,y,value,35,"bold",fill)
    txt(d,x,y+43,caption,17,"body",MUTED)

def center(i):
    return 142+132*(i%4),207+102*(i//4)
def segment(k,i):
    x,y=center(i); row=i//4; col=i%4
    # Each harness flit sits on one physical-direction link. Request channels
    # travel west/north; response channels east/south; Y writes east.
    if k=="xq":return ((x,y-9),((x-132 if col else 80),y-9))
    if k=="xr":return (((x-132 if col else 80),y),(x,y))
    if k=="wq":return ((x-9,y),(x-9,y-102 if row else 151))
    if k=="wr":return ((x+9,y-102 if row else 151),(x+9,y))
    if k=="yw":return ((x,y+9),((x+132 if col<3 else 644),y+9))
    raise ValueError(k)

def hero(t):
    im,d=canvas(1024,650)
    f=T[t]
    header(d,"OPTILEAN / ARRAY SIMULATOR","16 tiles. Composed guarantees.",
           "Actual simulation trace  •  4 × 4 matmul array  •  fixed-latency memory")
    rr(d,(28,134,681,589),18,SURFACE,LINE,1)
    rr(d,(695,134,995,589),18,SURFACE,LINE,1)
    # Physical direction channels and edge memory ports.
    for i in range(16):
        for k in C:
            a,b=segment(k,i);line(d,a,b,blend(LINE,C[k],.22),1.2)
    for j in range(4):
        x,_=center(j)
        rr(d,(x-26,141,x+32,167),7,CARD,blend(LINE,W,.6))
        txt(d,x+3,154,f"W{j}",14,"bold",W,"mm")
    for j in range(4):
        _,y=center(j*4)
        rr(d,(42,y-22,83,y+23),8,CARD,blend(LINE,X,.6))
        txt(d,62,y,f"X{j}",14,"bold",X,"mm")
        rr(d,(642,y-22,675,y+23),8,CARD,blend(LINE,Y,.6))
        txt(d,658,y,f"Y{j}",14,"bold",Y,"mm")
    # Draw activity as a short trailing 3-cycle window of real valid flits.
    for age in (2,1,0):
        j=max(0,t-age);snap=T[j]
        for k in C:
            for i,p in enumerate(snap['channels'][k]):
                if p is None:continue
                a,b=segment(k,i); c=C[k]
                intensity=(.95 if age==0 else .43 if age==1 else .23)
                line(d,a,b,blend(LINE,c,intensity),2.5 if age==0 else 1.5)
                # A short direction marker on the link; its presence is trace-derived.
                u=.58 if age==0 else .33
                q=(a[0]+(b[0]-a[0])*u,a[1]+(b[1]-a[1])*u)
                dot(d,*q,4.2 if age==0 else 2.8,blend(LINE,c,intensity))
    for i in range(16):
        x,y=center(i); stage=f['stage'][i]; done=f['done'][i]>=0
        complete=sum(v==1 for v in f['words'][i])
        active=stage['qa'] or stage['va'] or stage['qw'] or stage['vw'] or stage['full']
        rcol=Y if done else X if active else LINE
        dot(d,x,y,10,blend(CARD,rcol,.28),rcol,1.5)
        line(d,(x+7,y+7),(x+22,y+21),rcol,1.3)
        b=(x+14,y+13,x+94,y+63)
        rr(d,b,8,blend(CARD,Y,.13) if done else CARD,blend(LINE,rcol,.65),1.2)
        txt(d,x+24,y+20,f"T{i:02}",13,"bold",INK)
        if done:txt(d,x+84,y+25,"✓",16,"bold",Y,"rm")
        # 16 tiles × 16 packed words, actual correct words stored so far.
        for row in range(2):
            for col in range(8):
                n=row*8+col; val=f['words'][i][n]
                xx=x+23+col*8; yy=y+39+row*8
                rr(d,(xx,yy,xx+5.5,yy+5.5),1,Y if val==1 else "#ff8068" if val==-1 else LINE)
    # Right-side dashboard; readable at GitHub mobile width.
    done=sum(v>=0 for v in f['done'])
    words=sum(v==1 for m in f['words'] for v in m)
    txt(d,719,155,"LIVE REPLAY",15,"bold",Y)
    txt(d,719,180,f"{t:03}",52,"mono",INK)
    txt(d,844,204,"cycles",18,"body",MUTED)
    meter(d,(719,240,971,247),t/D['end'],X)
    number(d,719,266,f"{done:02}/16","cores done",Y if done==16 else INK)
    number(d,859,266,f"{words:03}","of 256 correct",Y if words==256 else INK)
    line(d,(719,341),(971,341),LINE)
    txt(d,719,357,"LEAN CONTRACTS",15,"bold",Y)
    txt(d,719,387,"≤ 10",32,"bold",W)
    txt(d,825,389,"cycles",18,"body",MUTED)
    txt(d,719,427,"router service",17,"body",MUTED)
    txt(d,719,454,"≤ 494",32,"bold",Y)
    txt(d,856,457,"cycles",18,"body",MUTED)
    txt(d,719,494,"every core done",17,"body",MUTED)
    rr(d,(714,526,976,568),8,blend(CARD,Y,.09),blend(LINE,Y,.45))
    if t>=D["end"]:
        txt(d,845,537,f"CORES DONE  •  CYCLE {D['allDone']}",13,"bold",Y,"mm")
        txt(d,845,554,f"LAST STORE  •  CYCLE {D['lastStore']}",13,"bold",Y,"mm")
    else:
        txt(d,845,547,"PROOF-ADMITTED PAIR",14,"bold",Y,"mm")
    # Simple legend; no dependence on color alone.
    for xx,c,label in [(41,X,"X reads"),(189,W,"W reads"),(337,Y,"Y writes")]:
        dot(d,xx+7,615,5,c);txt(d,xx+20,615,label,17,"body",MUTED,"lm")
    txt(d,1000,615,"Proof bounds ≠ replay measurements",14,"body",SUB,"rm")
    return fin(im,1024,650)

# Detailed route of the first X[0] transaction of bottom-right tile T15.
# Trace contains the actual request/response hop at every cycle from 1 to 10.
OWNER=15
def selected(cycle):
    f=T[cycle]
    if f['stage'][OWNER]['qa'] and f['stage'][OWNER]['aa']==0:return "request_stage",15,0
    if cycle==10 and f['stage'][OWNER]['va']:return "response_stage",15,f['stage'][OWNER]['da']
    for k in ("xq","xr"):
        for i,p in enumerate(f['channels'][k]):
            if p is not None and i+p[0]==OWNER:
                if k=="xq" and p[1]!=0:continue
                return k,i,p[2]
    return "idle",15,0
assert [selected(c)[0] for c in range(1,11)]==["request_stage","xq","xq","xq","xq","xr","xr","xr","xr","response_stage"]
def route_point(cycle):
    phase,i,_=selected(cycle)
    x=257+184*(i%4)
    if phase=="request_stage":return (x,373)
    if phase=="response_stage":return (x,373)
    if phase=="xq":return (x-77,215)
    if phase=="xr":return (x-77,281)
    return (810,373)
def routing(cycle, frac):
    im,d=canvas(1024,520)
    header(d,"OPTILEAN / ROUTER CONTRACT","Follow a single read.",
           "Actual X[0] request from tile T15  •  one memory round trip")
    rr(d,(28,134,995,421),18,SURFACE,LINE,1)
    # Diagram uses one horizontal row of four routers; W/Y omitted for clarity.
    rr(d,(48,192,140,303),13,CARD,blend(LINE,X,.55))
    txt(d,94,215,"X memory",15,"bold",X,"mm");txt(d,94,243,"word 0",16,"mono",INK,"mm")
    txt(d,94,268,"0x6907",15,"mono",X,"mm")
    for i in range(4):
        x=257+184*i
        for yy,side in ((215,"request"),(281,"response")):
            left=140 if i==0 else x-184
            # Directed link as distinct parallel path.
            if yy==215:arrow(d,(x-11,yy),(left+10,yy),blend(LINE,X,.35),2,7)
            else:arrow(d,(left+10,yy),(x-11,yy),blend(LINE,X,.35),2,7)
        line(d,(x,215),(x,281),LINE,2)
        rr(d,(x-19,231,x+19,267),8,CARD,blend(LINE,X,.8))
        txt(d,x,249,"R",17,"bold",X,"mm")
        line(d,(x,267),(x,331),LINE,2)
        rr(d,(x-63,331,x+63,403),12,CARD,X if i==3 else LINE,2 if i==3 else 1)
        txt(d,x,350,f"Tile T{12+i}",16,"bold",INK,"mm")
        txt(d,x,375,"matmul core",14,"body",MUTED,"mm")
    txt(d,151,176,"REQUEST  ←",16,"bold",X)
    txt(d,151,291,"RESPONSE  →",16,"bold",X)
    # Real route, eased only within a clock interval. Render recorded state at
    # integer cycles and show packet transition as an explanatory interpolation.
    phase,i,data=selected(cycle)
    prev=route_point(max(1,cycle-1)); now=route_point(cycle)
    u=1-(1-frac)**2
    px=prev[0]+(now[0]-prev[0])*u;py=prev[1]+(now[1]-prev[1])*u
    if cycle>1:line(d,prev,now,blend(LINE,X,.75),4)
    dot(d,px,py,14,blend(CARD,X,.32))
    dot(d,px,py,8,X)
    txt(d,48,145,f"Cycle {cycle:02}/10",16,"mono",MUTED)
    if cycle==1:label="T15 requests X[0]"
    elif phase=="xq":label="Request moves west through the routers"
    elif phase=="xr":label="Memory returns the word east"
    else:label="T15 receives 0x6907"
    txt(d,44,451,label,23,"bold",INK)
    txt(d,44,481,"Other traffic is omitted to isolate this transaction.",14,"body",SUB)
    rr(d,(724,444,995,501),10,blend(CARD,Y,.12),blend(LINE,Y,.5))
    txt(d,859,462,"ROUTER SERVICE BOUND",12,"bold",Y,"mm")
    txt(d,859,484,"≤ 10 cycles",22,"bold",Y,"mm")
    return fin(im,1024,520)

def export(name,frames,fps):
    out=ROOT/"assets"/name
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        for i,im in enumerate(frames):im.save(tmp/f"{i:04}.png")
        # Palette generated for the whole animation; use ordered dithering for
        # stable colors and diff rectangles for compact GitHub assets.
        subprocess.run(["ffmpeg","-hide_banner","-loglevel","error","-y","-framerate",str(fps),"-i",str(tmp/"%04d.png"),
                        "-vf","palettegen=stats_mode=diff:max_colors=160",str(tmp/"palette.png")],check=True)
        subprocess.run(["ffmpeg","-hide_banner","-loglevel","error","-y","-framerate",str(fps),"-i",str(tmp/"%04d.png"),"-i",str(tmp/"palette.png"),
                        "-lavfi","paletteuse=dither=bayer:bayer_scale=4:diff_mode=rectangle","-loop","0",str(out)],check=True)
    print(out, out.stat().st_size)

if __name__=="__main__":
    fps=12
    # Sample the full, exact run; hold the completed state so the result is legible.
    times=[round(5+(D["end"]-5)*i/107) for i in range(108)]+[D["end"]]*20
    export("array-replay.gif",(hero(t) for t in times),fps)
    hero(D["end"]).save(ROOT/"assets"/"array-replay.png")
    frames=[routing(c,(k+1)/5) for c in range(1,11) for k in range(5)] + [routing(10,1)]*17
    export("routing-replay.gif",frames,fps)
    routing(8,1).save(ROOT/"assets"/"routing-replay.png")
