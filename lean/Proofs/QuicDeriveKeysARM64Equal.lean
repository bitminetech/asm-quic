import Proofs.QuicDeriveKeysARM64Pad
namespace Quic.DeriveKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS} {k : Part} {done : List UInt8}

def trace (base sp dst : Address) (key iv hp : Quic.ExpandLabel.ARM64.Trace) : Trace :=
  ⟨prefixLog base sp ++ keyLog base,key,ivLog base,iv,padLog base dst ++ hpLog base,hp,
    restoreLog base (sp-96)⟩

def first (base : Address) (s : State) := next base s [] .key
def second (base : Address) (s : State) := next base s (first base s) .iv
def padded (base : Address) (s : State) := second base s ++ [0,0,0,0]

theorem firstSize : (first base s).length = Part.iv.start := by
  simp [first,next,size,Part.length,Part.start]

theorem secondSize : (second base s).length = 28 := by
  simp [second,first,next,size,Part.length]

theorem paddedSize : (padded base s).length = Part.hp.start := by
  simp [padded,secondSize,Part.start]

theorem complete (e : Entry base s) {x y z} {b c d f : State}
    (head : Path base (saving base s 6) (keyLog base) t)
    (key : Call os base t b x) (middle : Path base b (ivLog base) c)
    (iv : Call os base c d y) (pad : Path base d (padLog base (reg s 1)) (op25 d))
    (last : Path base (op25 d) (hpLog base) f)
    (hp : Call os base f u z)
    (h : Returned base s u .hp (next base s (padded base s) .hp)) :
    Run os base s (trace base s.sp (reg s 1) x y z) := by
  have w : Written base s u := ⟨h.pc,h.sp,h.live,h.keep,h.image e,h.slots⟩
  obtain ⟨out,path,mem,sp,pc,live,ret,regs⟩ := restorePath e w
  refine ⟨t,b,c,d,f,u,out,(prefixPath e).trans head,rfl,key,middle,rfl,iv,pad.trans last,
    rfl,hp,path,rfl,live,pc,sp,ret.trans ?_,regs,?_⟩
  · rw [h.result,Quic.HkdfExtract.plus];rfl
  · rw [mem]
    simpa only [next,padded,second,first,List.nil_append,Post,reference] using h.progress

theorem equal (os : OS) (base : Address) : EqualAt os base := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,head,r⟩ := keyPath e
  obtain ⟨b,head',r'⟩ := keyPath f
  obtain ⟨key,c,d,ca,cb,h,h'⟩ := pair e f g j pub r r' rfl rfl
  obtain ⟨u,mid,q⟩ := ivPath e h.toResident h.toHeld h.pc
  obtain ⟨v,mid',q'⟩ := ivPath f h'.toResident h'.toHeld h'.pc
  obtain ⟨iv,l,m,ia,ib,i,i'⟩ := pair e f g j pub q q' firstSize firstSize
  obtain ⟨pad,w,held,loc⟩ := padPath e i secondSize
  obtain ⟨pad',w',held',loc'⟩ := padPath f i' secondSize
  obtain ⟨o,last,k⟩ := hpPath e w held loc
  obtain ⟨p,last',k'⟩ := hpPath f w' held' loc'
  obtain ⟨hp,x,y,ha,hb,z,z'⟩ := pair e f g j pub k k' paddedSize paddedSize
  refine ⟨_,complete e head ca mid ia pad last ha z,?_⟩
  rw [pub.1,pub.2.2.1]
  exact complete f head' cb mid' ib pad' last' hb z'

#print axioms equal
end Quic.DeriveKeys.ARM64
