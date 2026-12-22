import Expected.QuicInstallKeysARM64Outcome
import Proofs.QuicDeriveKeysARM64Equal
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


def Sustained (os : OS) (base : Address) (s : State) (log : Trace) :=
  ∃ out, RunTo os base s out log ∧ Retained s.mem out.mem ∧
    ∀ a, clear s a → out.mem.cells a = s.mem.cells a

theorem sustain (e : Entry base s) {x y z} {b c d f : State}
    (head : Path base (saving base s 6) (keyLog base) t)
    (key : Call os base t b x) (middle : Path base b (ivLog base) c)
    (iv : Call os base c d y) (pad : Path base d (padLog base (reg s 1)) (op25 d))
    (last : Path base (op25 d) (hpLog base) f)
    (hp : Call os base f u z)
    (h : Returned base s u .hp (next base s (padded base s) .hp)) :
    Sustained os base s (trace base s.sp (reg s 1) x y z) := by
  have w : Written base s u := ⟨h.pc,h.sp,h.live,h.keep,h.image e,h.slots⟩
  obtain ⟨out,path,mem,sp,pc,live,ret,regs⟩ := restorePath e w
  refine ⟨out,?_,by rw [mem];exact h.keep,by rw [mem];exact h.cells⟩
  refine ⟨t,b,c,d,f,u,(prefixPath e).trans head,rfl,key,middle,rfl,iv,pad.trans last,
    rfl,hp,path,rfl,live,pc,sp,ret.trans ?_,regs,?_⟩
  · rw [h.result,Quic.HkdfExtract.plus];rfl
  · rw [mem]
    simpa only [next,padded,second,first,List.nil_append,Post,reference] using h.progress

theorem equalSustained (os : OS) (base : Address) : ∀ s t, Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Sustained os base s log ∧ Sustained os base t log := by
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
  refine ⟨_,sustain e head ca mid ia pad last ha z,?_⟩
  rw [pub.1,pub.2.2.1]
  exact sustain f head' cb mid' ib pad' last' hb z'

#print axioms equalSustained
end Quic.DeriveKeys.ARM64
