import Proofs.QuicFinishedMacRISCV64Resident
import Proofs.QuicDeriveKeysRISCV64Bridge

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



variable {rights : Native.Rights} {l : Quic.ExpandLabel.RISCV64.Trace}

structure Derived (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 88
  held : Resident p s t
  effect : Expanded (bottom s) 1920 (pointers base s) (count p s) (view p s).byteAt (view p t).byteAt

theorem Ready.finish (r : Ready p base s t) (e : Entry p base s perm)
    (run : Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) t u perm l)
    (init : Native.Initialized u) : Derived p base s u := by
  obtain ⟨_,_,_,_,_,_,⟨pc,sp,regs,_,frame,post⟩,_⟩ := run
  rw [r.low,r.args] at post
  have res : Resident p s t :=
    ⟨r.held.sp,r.held.tlsPtr,r.held.outPtr,r.held.init,r.held.slots,r.headers⟩
  refine ⟨⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame (frame_weaken frame ?_)⟩,
    res.resume sp regs init ?_,expanded e.buffers e.literal ?_ (by decide : 1520 ≤ 1920) post _⟩
  · intro i
    unfold Quic.ExpandLabel.RISCV64.writes
    rw [r.low,r.args]
    rintro (⟨j,hj,eq⟩|hit)
    · exact .inl ⟨j,by omega,eq⟩
    · exact ownRegion (k:=1656) (n:=32) (by decide) hit
  · intro i hi sep
    rw [localAddr]
    have idx := (total e).index (i:=1520 + i) (by omega)
    have key := (total e).index (i:=1656) (by decide)
    apply post.2
    · change ¬within (bottom s) 1520 (atByte (bottom s) (1520 + i))
      unfold within;omega
    · change ¬within (atByte (bottom s) 1656) 32 (atByte (bottom s) (1520 + i))
      unfold within;omega
  · exact fun a far => r.held.same a (fun hit => far (narrow e hit))

def Expansion (p : Placement) (base : Address) (t u : RAMMachine) (perm : Native.Rights)
    (l : Quic.ExpandLabel.RISCV64.Trace) :=
  Quic.ExpandLabel.RISCV64.Entry p (expandPC base) t perm ∧
    Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) t u perm l

theorem expandPair (e : Entry p base s perm) (f : Entry p base z rights)
    (g : Grants p base s perm) (j : Grants p base z rights) (pub : Public p s z)
    (r : Ready p base s t) (q : Ready p base z w) :
    ∃ log u v, Expansion p base t u perm log ∧ Expansion p base w v rights log ∧
      Derived p base s u ∧ Derived p base z v := by
  have left := r.entry e g
  have right := q.entry f j
  obtain ⟨log,⟨u,a,ai⟩,⟨v,b,bi⟩⟩ := Quic.ExpandLabel.RISCV64.equalInitialized p (expandPC base)
    t w perm rights left right (r.visible q pub)
  exact ⟨log,u,v,⟨left,a⟩,⟨right,b⟩,r.finish e a ai,q.finish f b bi⟩

end Quic.FinishedMac.RISCV64
