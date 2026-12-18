import Proofs.QuicDerTimeRISCV64Width

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {n i : Nat}

structure Sized (a : Invocation) (s : RAMMachine) (n i : Nat) : Prop where
  it : Iteration a s n i 144
  copied : Copied .linuxRV a.b (piece a.input n i) (piece a.input n i).length (bytes a s)
  extent : wordAt (bytes a s) (a.b.stage .linuxRV) = BitVec.ofNat 64 (piece a.input n i).length

def sizeLog (b : Buffers) : List Event :=
  [⟨b.entry + 142,2,[(.write,b.stage .linuxRV,8)]⟩]

theorem writeSize (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (it : Iteration a s n i 142)
    (h : Copied .linuxRV a.b (piece a.input n i) (piece a.input n i).length (bytes a s)) :
    ∃ t, Runs a (sizeLog a.b) s t ∧ Sized a t n i := by
  have g := e.geometry
  have slot := g.countCell
  let v := BitVec.ofNat 64 (count n i)
  have p : At (a := a) load s 142 := ⟨by rw [←e.link.current];exact it.pc,it.frame.1⟩
  have wr : canWrite a.b (a.b.stage .linuxRV) 8 :=
    ⟨.inr (.inr rfl),slot.aligned,.inr slot.write⟩
  obtain ⟨log,next⟩ := one_store8 e p (by decide) (base := 2) (src := 18)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ v _ it.stack it.cursor.width 112 rfl rfl wr slot.aligned
  let u := storeStep load.actualEntry 142 s (a.physical (a.b.stage .linuxRV)) 8 (v.setWidth (8*8))
  change At (a := a) load u 144 at next
  obtain ⟨f,eq⟩ := store_at e it.frame next.frame wr (off := 142) (w := v) rfl
  have change : Work .linuxRV a.b (bytes a s) (bytes a u) := by
    rw [eq]
    exact Work.count _ _ _
  refine ⟨u,?_,⟨?_,bank_update e it.bank change.localChange,
    it.parsed.work g (by omega) change,?_,f,it.stack.storeKeep⟩,?_,?_⟩
  · simp only [observe,e.width,reg2 it.stack] at log
    unfold sizeLog
    rw [e.link.current]
    exact log
  · exact ⟨it.cursor.pos.storeKeep,it.cursor.width.storeKeep,it.cursor.ptr.storeKeep,
      it.cursor.stop.storeKeep,it.cursor.tag.storeKeep,it.cursor.out.storeKeep⟩
  · rw [e.link.current];exact next.pc
  · rw [eq]; exact h.count _
  · rw [eq,wordWritten,sh.length hi]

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
  refine ⟨ran,read_put _ _ _,((f.next _).update _ _ (by simp [duringCall])).pc _,?_⟩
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

end Quic.DerTime.RISCV64
