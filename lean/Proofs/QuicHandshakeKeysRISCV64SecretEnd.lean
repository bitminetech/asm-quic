import Proofs.QuicHandshakeKeysRISCV64SecretCall
noncomputable section
namespace Quic.HandshakeKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {rights : Native.Rights} {d : Side} {ra : Nat}

def AfterSecret (p : Placement) (base : Address) (s t u : RAMMachine) (d : Side) (ra : Nat) :=
  Resident p base s u ∧ At p base s u ra ∧
    Quic.DeriveSecret.Post (stack s-1632) 1632 (derive (pointers base s) d) (count p s) (view p t).byteAt (view p u).byteAt

theorem ReadySecret.finish (r : ReadySecret p base s t d ra) (e : Entry p base s perm) {log}
    (run : Quic.DeriveSecret.RISCV64.RunTo p (secretPC base) t u perm log) (init : Native.Initialized u) :
    AfterSecret p base s t u d ra := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pc,sp,regs,ret,post,frame⟩ := run
  have recent : Frame t u (extra p s) := frame_weaken frame (fun _ => r.writes)
  have pos : At p base s u ra :=
    ⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame (frame_weaken recent (fun _ w => .inr w))⟩
  have len : Quic.DeriveSecret.RISCV64.count p t = count p s := r.countEq e
  rw [Quic.DeriveSecret.RISCV64.bottom,r.spEq,r.args,len] at post
  refine ⟨r.resume e sp regs init recent ?_,pos,post⟩
  intro a f w
  have far := fun x => f (smaller e (n:=1632) (by decide) a x)
  apply post.frame a far (fun h => w (.inl (.inl (.inl h))))
  intro h
  apply w
  left;left;right
  change within (buffer (pointers base s) d) 32 a at h
  have := slotLoc e.inputs d
  have := slotBounds d
  have := (locations e.inputs).secret
  unfold within at *
  omega

theorem secretPair (e : Entry p base s perm) (f : Entry p base x rights)
    (g : Grants p base s perm) (j : Grants p base x rights) (pub : Public p s x)
    (r : ReadySecret p base s t d ra) (q : ReadySecret p base x y d ra) :
    ∃ log u v, Secret p base t u perm log ∧ Secret p base y v rights log ∧
      AfterSecret p base s t u d ra ∧ AfterSecret p base x y v d ra := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ := Quic.DeriveSecret.RISCV64.equalSustained
    (secretPC base) p t y perm rights l m (r.visible q e f pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w wi,q.finish f z zi⟩

end Quic.HandshakeKeys.RISCV64
