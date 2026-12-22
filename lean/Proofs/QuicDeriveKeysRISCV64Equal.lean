import Proofs.QuicDeriveKeysRISCV64Key
import Proofs.QuicDeriveKeysRISCV64Iv
import Proofs.QuicDeriveKeysRISCV64Hp
import Proofs.QuicDeriveKeysRISCV64Pad
import Proofs.QuicDeriveKeysRISCV64Restore
noncomputable section
namespace Quic.DeriveKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Part} {done : List UInt8}


def prefixLog (base sp : Address) := [quiet base 0] ++ (List.range 13).map (spillEvent base sp)

def trace (base sp dst : Address) (key iv hp : Quic.ExpandLabel.RISCV64.Trace) : Trace :=
  ⟨prefixLog base sp ++ keyLog base,key,ivLog base,iv,padLog base dst ++ hpLog base,hp,
    restoreLog base sp⟩

def first (p : Placement) (base : Address) (s : RAMMachine) := next p base s [] .key
def second (p : Placement) (base : Address) (s : RAMMachine) := next p base s (first p base s) .iv
def padded (p : Placement) (base : Address) (s : RAMMachine) := second p base s ++ [0,0,0,0]

theorem firstSize : (first p base s).length = Part.iv.start := by
  simp [first,next,size,Part.length,Part.start]

theorem secondSize : (second p base s).length = 28 := by
  simp [second,first,next,size,Part.length]

theorem paddedSize : (padded p base s).length = Part.hp.start := by
  simp [padded,secondSize,Part.start]

theorem complete (e : Entry p base s perm) {x y z} {a b c d f m : RAMMachine}
    (pre : Path base s (prefixLog base (stack s)) a)
    (head : Path base a (keyLog base) t)
    (key : Call p base t b perm x) (middle : Path base b (ivLog base) c)
    (iv : Call p base c d perm y) (pad : Path base d (padLog base (dstPtr s)) m)
    (last : Path base m (hpLog base) f)
    (hp : Call p base f u perm z)
    (h : Returned p base s u .hp (next p base s (padded p base s) .hp)) :
    Run p base s perm (trace base (stack s) (dstPtr s) x y z) := by
  have w : Written p base s u := by
    refine ⟨h.pos,h.sp,h.slots,?_,?_⟩
    · have r := h.result
      rw [Quic.HkdfExtract.plus] at r
      exact r
    · simpa only [next,padded,second,first,List.nil_append,Post,reference] using h.progress
  obtain ⟨out,path,post⟩ := restorePath e w
  exact ⟨t,b,c,d,f,u,out,pre.trans head,rfl,key,middle,rfl,iv,pad.trans last,rfl,hp,path,rfl,post⟩

theorem equal (base : Address) : EqualAt base := by
  rintro p s t ra rb ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨sa,pre,ka⟩ := pushAll e (Nat.le_refl 13)
  obtain ⟨sb,pre',kb⟩ := pushAll f (Nat.le_refl 13)
  obtain ⟨a,head,r⟩ := keyPath e ka
  obtain ⟨b,head',r'⟩ := keyPath f kb
  obtain ⟨key,c,d,ca,cb,h,h'⟩ := pair e f g j pub r r' rfl rfl
  obtain ⟨u,mid,q⟩ := ivPath e h.toHeld h.pos
  obtain ⟨v,mid',q'⟩ := ivPath f h'.toHeld h'.pos
  obtain ⟨iv,l,m,ia,ib,i,i'⟩ := pair e f g j pub q q' firstSize firstSize
  obtain ⟨_,pad,held,loc⟩ := padPath e i secondSize
  obtain ⟨_,pad',held',loc'⟩ := padPath f i' secondSize
  obtain ⟨o,last,k⟩ := hpPath e held loc
  obtain ⟨o',last',k'⟩ := hpPath f held' loc'
  obtain ⟨hp,x,y,ha,hb,z,z'⟩ := pair e f g j pub k k' paddedSize paddedSize
  refine ⟨_,complete e pre head ca mid ia pad last ha z,?_⟩
  have sp : stack s = stack t := congrArg (fun x => x-112) pub.1
  rw [sp,pub.2.2.1]
  exact complete f pre' head' cb mid' ib pad' last' hb z'

#print axioms equal
end Quic.DeriveKeys.RISCV64
