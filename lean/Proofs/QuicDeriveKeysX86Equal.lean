import Proofs.QuicDeriveKeysX86Pad
namespace Quic.DeriveKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS} {k : Part} {done : List UInt8}

def trace (base sp dst : Val) (key iv hp : Quic.ExpandLabel.X86_64.Trace) : Trace :=
  ⟨saveLog base sp 6 ++ keyLog base sp,key,ivLog base sp,iv,padLog base dst ++ hpLog base sp,hp,
    popLog base sp⟩

def first (base : Val) (s : Cpu) := next base s [] .key
def second (base : Val) (s : Cpu) := next base s (first base s) .iv
def padded (base : Val) (s : Cpu) := second base s ++ [0,0,0,0]

theorem firstSize : (first base s).length = Part.iv.start := by
  simp [first,next,size,Part.length,Part.start]

theorem secondSize : (second base s).length = 28 := by
  simp [second,first,next,size,Part.length]

theorem paddedSize : (padded base s).length = Part.hp.start := by
  simp [padded,secondSize,Part.start]

theorem complete (e : Entry base s) {x y z} {b c d f : Cpu}
    (head : Path base (afterPush .currentUnix s 6) (keyLog base s.regs.rsp) t)
    (key : Call os base t b x) (middle : Path base b (ivLog base s.regs.rsp) c)
    (iv : Call os base c d y) (pad : Path base d (padLog base s.regs.rsi) (op90 d))
    (last : Path base (op90 d) (hpLog base s.regs.rsp) f)
    (hp : Call os base f u z)
    (h : Returned base s u .hp (next base s (padded base s) .hp)) :
    Run os base s (trace base s.regs.rsp s.regs.rsi x y z) := by
  have w : Written base s u := ⟨h.image e (by simp [next,padded,second,first,size,Part.length]),
    h.live,h.pc,h.sp,h.stack⟩
  obtain ⟨out,path,mem,sp,pc,live,ret,regs⟩ := restorePath e w
  refine ⟨t,b,c,d,f,u,out,(savePath e 6 (by decide)).trans head,rfl,key,middle,rfl,iv,pad.trans last,
    rfl,hp,path,rfl,live,pc,sp,ret.trans ?_,regs,?_⟩
  · rw [h.result,Quic.HkdfExtract.plus];rfl
  · rw [mem]
    simpa only [next,padded,second,first,List.nil_append,Post,reference] using h.progress

theorem equal (os : OS) (base : Val) : EqualAt os base := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,head,r⟩ := keyPath e
  obtain ⟨b,head',r'⟩ := keyPath f
  obtain ⟨key,c,d,ca,cb,h,h'⟩ := pair e f g j pub r r' rfl rfl
  obtain ⟨u,mid,q⟩ := ivPath e h.toResident h.toHeld h.pc h.sp (by simp [next,size,Part.length])
  obtain ⟨v,mid',q'⟩ := ivPath f h'.toResident h'.toHeld h'.pc h'.sp (by simp [next,size,Part.length])
  obtain ⟨iv,l,m,ia,ib,i,i'⟩ := pair e f g j pub q q' firstSize firstSize
  obtain ⟨pad,w,held,loc⟩ := padPath e i secondSize
  obtain ⟨pad',w',held',loc'⟩ := padPath f i' secondSize
  obtain ⟨o,last,k⟩ := hpPath e w held loc i.sp (by simp [next,size,Part.length])
  obtain ⟨p,last',k'⟩ := hpPath f w' held' loc' i'.sp (by simp [next,size,Part.length])
  obtain ⟨hp,x,y,ha,hb,z,z'⟩ := pair e f g j pub k k' paddedSize paddedSize
  refine ⟨_,complete e head ca mid ia pad last ha z,?_⟩
  rw [pub.1,pub.2.2.1]
  exact complete f head' cb mid' ib pad' last' hb z'

#print axioms equal
end Quic.DeriveKeys.X86_64
