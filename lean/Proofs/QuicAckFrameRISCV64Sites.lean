import Proofs.QuicAckFrameDeposit
import Proofs.QuicAckFrameRISCV64Push
import Proofs.QuicAckFrameRISCV64Return

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
def putBegin (k : Fin 6) : Nat := [86, 202, 276, 360, 460, 534][k.val]!

def displacement (k : Fin 6) : BitVec 21 :=
  ([-54452, -54568, -54642, -54726, -54826, -54900] : List (BitVec 21))[k.val]!

theorem toPut (e : Loaded l a) (k : Fin 6) :
    a.b.entry + BitVec.ofNat 64 (putBegin k + 14) + sign_extend (m := 64) (displacement k) = a.b.child .put := by
  have all : ∀ k : Fin 6, (callSite .linuxRV k).entry - (linkMap .linuxRV).entry =
      BitVec.ofNat 64 (putBegin k + 14) + sign_extend (m := 64) (displacement k) := by
    decide +kernel
  rw [← e.bound.child k,(a.calls k).entryIdentity,(e.link k).1,(e.link k).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc]
  exact slide _ _ _ _ (all k)

theorem fromPut (e : Loaded l a) (k : Fin 6) :
    continuation (a.calls k) = a.b.entry + BitVec.ofNat 64 (putBegin k + 18) := by
  have all : ∀ k : Fin 6, putOffset .linuxRV k + Profile.linuxRV.callLength =
      putBegin k + 18 := by decide +kernel
  rw [continuation,e.bound.call k,BitVec.add_assoc,← BitVec.ofNat_add,all]

variable {load : Load .linuxRV}

def callStep (base : Address) (off : Nat) (dest : Address) (s : RAMMachine) : RAMMachine :=
  put (put (put (stage base off s) .nextPC dest) .x1 (address base (off+4))) .PC dest

theorem one_call (e : Loaded load a) {i : Nat} (h : At (a := a) load s i)
    (site : i ∈ rvSites) (width : instructionWidth i = 4)
    (delta : BitVec 21) (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt i)) =
      .JAL (delta, r 1)) (dest : Address)
    (target : (buffers a).entry + BitVec.ofNat 64 i + sign_extend (m := 64) delta = dest)
    (align : dest.toNat % 4 = 0) :
    let t := callStep load.actualEntry i dest s
    Runs a [observe (address load.actualEntry i) i s] s t ∧
      t.regs.get? .PC = some dest ∧ CallFrame a t ∧
      t.regs.get? .x1 = some (address (buffers a).entry (i+4)) := by
  let st := stage load.actualEntry i s
  have f := h.frame.trans (stage_frame a load.actualEntry i s)
  have pc : st.regs.get? .PC = some (address load.actualEntry i) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have next : st.regs.get? .nextPC = some (address load.actualEntry (i+4)) := by
    unfold st stage
    rw [read_put,address,address,width,BitVec.add_assoc,BitVec.ofNat_add]
  have aligned : Sail.BitVec.access dest 0 = 0#1 := halfword_aligned_of_toNat _ (by omega)
  rw [e.entry] at target
  change address load.actualEntry i + sign_extend (m := 64) delta = dest at target
  have effect := callEffect st _ _ delta pc next (target.symm ▸ aligned) (e.controls _ f).2.1
  rw [target] at effect
  have ran := retire_linked_at e h site dest (after :=
    put (put st .nextPC dest) .x1 (address load.actualEntry (i+4))) (by
      unfold executeLeaf
      rw [encoding]
      exact effect)
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  refine ⟨⟨ran, ((((Quic.HeapAlloc.RISCV64.KeepsRegs.refl s).set _ _).set _ _).set _ _).set _ _⟩,
    read_put _ _ _,((f.next _).update _ _ (by simp [duringCall])).pc _,?_⟩
  rw [e.entry]
  exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem HasWord.callKeep {k i : Nat} {v dest base : Address}
    (h : HasWord s k v) (diff : xreg k ≠ .x1) : HasWord (callStep base i dest s) k v := by
  have p : xreg k ≠ .PC := by unfold xreg; split <;> decide
  have n : xreg k ≠ .nextPC := by unfold xreg; split <;> decide
  unfold HasWord at *
  split at h <;> rename_i test
  · simpa only [if_pos test] using h
  simpa only [if_neg test,callStep,stage,read_put_other _ _ _ _ p,read_put_other _ _ _ _ n,
    read_put_other _ _ _ _ diff] using h




def putJump (e : Loaded l a) (z : Environment a)
    (p : At (a := a) l s (putBegin k + 14)) :=
  one_call e p (by rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel)
    (by rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    (displacement k) (by rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    (a.b.child .put) (toPut e k) z.aligned

end Quic.AckFrame.RISCV64
