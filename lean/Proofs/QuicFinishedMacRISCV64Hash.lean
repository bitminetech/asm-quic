import Proofs.QuicFinishedMacRISCV64HashFrame
import Proofs.QuicDeriveSecretRISCV64Bridge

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



open Quic.MessageHash.RISCV64 (RunTo)
variable {rights : Native.Rights} {pre tail : List Observation} {body : List Crypto.RISCV64.Access}

structure Digested (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 94
  held : Resident p s t
  effect : Hashed (bottom s) 1920 (pointers base s) (count p s) (view p s).byteAt (view p t).byteAt

theorem keySame (keep : ∀ i, 136 ≤ i → i < 168 →
      (view p u).byteAt (offset (stack s) i) = (view p t).byteAt (offset (stack s) i)) :
    Quic.ExpandLabel.collect (view p u).byteAt (offset (bottom s) 1656) 32 =
      Quic.ExpandLabel.collect (view p t).byteAt (offset (bottom s) 1656) 32 := by
  apply Quic.ExpandLabel.collect_eq
  intro j hj
  have eq := keep (136+j) (by omega) (by omega)
  rw [localAddr,← Nat.add_assoc,← offsetPlus] at eq
  exact eq

theorem Entered.finish (r : Entered p base s t) (e : Entry p base s perm)
    (run : RunTo p (hashPC base) t u pre body tail) (init : Native.Initialized u) :
    Digested p base s u := by
  obtain ⟨_,_,_,_,_,_,_,_,pc,sp,_,regs,out,frame⟩ := run
  have f := frame_weaken frame (fun _ h => r.innerScope h)
  rw [r.digestEq e,r.tlsEq] at out
  refine ⟨⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame (frame_weaken f (fun _ h => Quic.FinishedMac.RISCV64.innerScope h))⟩,
    r.held.resume sp regs init (fun _ hi _ => localSame e f (by omega)),
    hashed e.buffers e.length r.effect ?_ (keySame (fun _ _ hi => localSame e f (by omega))) ?_⟩
  · exact Quic.MessageHash.matches_collect (n:=32) out
  · intro a far d
    exact innerSame e f (fun hit => far ⟨hit.1,by have := hit.2;omega⟩) d

theorem hashPair (e : Entry p base s perm) (f : Entry p base z rights)
    (g : Grants p base s perm) (j : Grants p base z rights) (pub : Public p s z)
    (r : Entered p base s t) (q : Entered p base z w) :
    ∃ pre body tail u v, RunTo p (hashPC base) t u pre body tail ∧
      RunTo p (hashPC base) w v pre body tail ∧ Digested p base s u ∧ Digested p base z v := by
  have publicData : PublicEquivalent t w := by
    refine ⟨r.pc.trans q.pc.symm,?_,?_,r.linkEq.trans q.linkEq.symm⟩
    · rw [r.held.spEq,q.held.spEq,stack,stack,pub.1]
    · rw [r.tlsEq,q.tlsEq,pub.2.2.2.1]
  have cnt : Native.countAt p t = Native.countAt p w := by
    rw [r.countEq e,q.countEq f,pub.2.2.2.2.2]
  obtain ⟨pre,body,tail,u,v,ui,vi,a,b⟩ := Native.equalInitialized (hashPC base) p t w perm rights
    (r.entry g) (q.entry j) publicData cnt
  exact ⟨pre,body,tail,u,v,a,b,r.finish e a ui,q.finish f b vi⟩

#print axioms hashPair

end Quic.FinishedMac.RISCV64
