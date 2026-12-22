import Proofs.QuicKeyUpdateRISCV64Util
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {off : Nat}


variable {i j : Nat} {z w : Address}

def localField (i : Nat) := i ∈ [1688,1696,1992,2000,2016]
instance (i : Nat) : Decidable (localField i) := by unfold localField;infer_instance

theorem fieldGrant (s : RAMMachine) (ok : localField i) :
    writeAt s (offset (conn s) i) 8 := .inr ⟨rfl,i,ok,rfl⟩

theorem localField.fit (ok : localField i) : i+8 ≤ 2024 := by
  simp [localField] at ok;omega

theorem localField.permit (ok : localField i) : Allowed i 8 := by
  simp [localField] at ok
  rcases ok with rfl|rfl|rfl|rfl|rfl <;> decide

def putField (p : Placement) (s t : RAMMachine) (z : Address) (i : Nat) (w : Address) :=
  store p t z (offset (conn s) i) 8 w

theorem fieldChange (e : Entry p base s perm) (ok : localField i) :
    Change (bottom s) 1984 (pointers base s) i 8 (view p t).byteAt
      (view p (putField p s t z i w)).byteAt := by
  intro a _ f
  apply outside e (fieldGrant s ok)
  intro k hk eq
  subst a
  exact f (Quic.HkdfExtract.inside (e.inputs.span ok.fit (by decide)).bound hk)

theorem fieldSlots (e : Entry p base s perm) (ok : localField i) (old : Slots p s t 13) :
    Slots p s (putField p s t z i w) 13 := by
  intro j hj
  refine Eq.trans ?_ (old j hj)
  apply mapped_agrees
  intro k hk
  apply outside e (fieldGrant s ok)
  intro l hl eq
  have inField : writable (pointers base s) (offset (offset (conn s) i) l) :=
    e.inputs.allow ok.permit (by decide) (Quic.HkdfExtract.inside (e.inputs.span ok.fit (by decide)).bound hl)
  rw [slot,addOffset] at eq
  exact e.expandSep _ (by omega) (.inr ⟨_,inField,congrArg (fun a => (p.physical a).toNat) eq.symm⟩)

theorem Resident.fieldStore (r : Resident p base s t) (e : Entry p base s perm) (ok : localField i)
    (f : Frame s (putField p s t z i w) (writes p s)) :
    Resident p base s (putField p s t z i w) :=
  ⟨r.sp.stored,r.owner.stored,initializedStore r.init,fieldSlots e ok r.slots,f,
    r.effect.trans ((fieldChange e ok).framed e.inputs ok.permit (by decide))⟩

theorem readField (e : Entry p base s perm) (ok : localField i) :
    mappedBytes (view p (putField p s t z i w)) (offset (conn s) i) 8 = w :=
  storedWord e (fieldGrant s ok) w

theorem otherField (e : Entry p base s perm) (ok : localField i) (ok' : localField j)
    (diff : i+8 ≤ j ∨ j+8 ≤ i) :
    mappedBytes (view p (putField p s t z i w)) (offset (conn s) j) 8 =
      mappedBytes (view p t) (offset (conn s) j) 8 := by
  apply mapped_agrees
  exact (fieldChange e ok).stable e.inputs (by have := ok.fit;omega) ok'.fit diff.symm

structure Tail (p : Placement) (s t : RAMMachine) : Prop where
  sp : HasWord t 2 (stack s)
  owner : HasWord t 9 (conn s)
  slots : Slots p s t 13
  result : HasWord t 10 (conn s+1944)

theorem Tail.setReg (r : Tail p s t) (_ : xreg 5 ≠ .x2) (_ : xreg 5 ≠ .x9)
    (_ : Frame s (set t z 5 w) (writes p s)) :
    Tail p s (set t z 5 w) :=
  ⟨r.sp.keep (by decide),r.owner.keep (by decide),r.slots,r.result.keep (by decide)⟩

theorem Tail.fieldStore (r : Tail p s t) (e : Entry p base s perm) (ok : localField i)
    (_ : Frame s (putField p s t z i w) (writes p s)) :
    Tail p s (putField p s t z i w) :=
  ⟨r.sp.stored,r.owner.stored,fieldSlots e ok r.slots,r.result.stored⟩

end Quic.KeyUpdate.RISCV64
