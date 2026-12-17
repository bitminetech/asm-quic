import Proofs.QuicStreamNewRISCV64Stage
import Proofs.QuicStreamNewSpill

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem wrapper_bytes (e : Loaded load a) (f : CallFrame a s) :
    readsImage (mappedRead a.physical s) (buffers a).entry (fetchImage .linuxRV) := by
  intro i hi
  have scope := e.geometry.site .wrapper (d := i) hi
  have protectedAt := e.codeProtected _ (Part.member .wrapper _ _) _ scope
  have fixed := f.ram _ protectedAt
  change a.initial.mem[(a.physical ((buffers a).entry + BitVec.ofNat 64 i)).toNat]? =
    s.mem[(a.physical ((buffers a).entry + BitVec.ofNat 64 i)).toNat]? at fixed
  unfold mappedRead
  rw [← fixed,e.entry]
  exact e.wrapperCode i hi

theorem lookup_code (e : Loaded load a) (f : Framed a s) :
    LookupCode .linuxRV (buffers a) load a.calls (mapping a s).byteAt
      (fun v n => ∀ i, i < n → (mapping a s).executable (v + BitVec.ofNat 64 i))
      (frameBase (buffers a)) (inputCell (buffers a)) (outputCell (buffers a)) := by
  refine ⟨e.geometry,e.link,e.incoming.1,congrArg (·.actualEntry) e.caller,
    wrapper_bytes e f.1,?_,by rfl,by rfl,(outputCell_fit e).read⟩
  exact fun _ _ _ _ _ => trivial

theorem cells_apart (e : Loaded load a) :
    (Region.mk (outputCell (buffers a)) 8).Disjoint ⟨inputCell (buffers a),8⟩ := by
  have valid := (outputCell_fit e).fit
  have lo := e.geometry.stackNonWrapping
  rw [(sizes (buffers a)).stack] at lo
  intro v x y
  unfold Region.Contains at x y
  dsimp only at x y
  have high : (inputCell (buffers a)).toNat + 8 = (outputCell (buffers a)).toNat := by
    unfold inputCell outputCell frameBase
    bv_omega
  omega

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
  have effect := callEffect st _ _ delta pc next (target.symm ▸ aligned) (e.live _ f).2.1
  rw [target] at effect
  have ran := retire_linked_at e h site dest (after :=
    put (put st .nextPC dest) .x1 (address load.actualEntry (i+4))) (by
      unfold executeLeaf Quic.HeapFree.RISCV64.executeLeaf
      rw [encoding]
      exact effect)
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  refine ⟨ran,read_put _ _ _,((f.next _).update _ _ (.inl (by simp [duringCall]))).pc _,?_⟩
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

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load .linuxRV} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap .linuxRV).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem alloc_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 56 + sign_extend (m := 64) (-37864 : BitVec 21) = (buffers a).allocEntry := by
  have h := call_target e e.link.alloc (-37808) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem conn_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 84 + sign_extend (m := 64) (-37556 : BitVec 21) = (buffers a).connEntry := by
  have h := call_target e e.link.conn (-37472) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h

theorem index_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 184 + sign_extend (m := 64) (-37560 : BitVec 21) = (buffers a).indexEntry := by
  have h := call_target e e.link.index (-37376) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h

variable {m : Bytes}
variable {d n : Nat}

theorem Control.stored (c : Control a m s) (e : Loaded load a)
    (fit : d + 8 ≤ (buffers a).extent) (bound : n < 2^64)
    (store : bytes a t = written (bytes a s) (ptr (buffers a) d) (BitVec.ofNat 64 n)) :
    View (buffers a) (bytes a t) ((Write.mk d 8 n).apply m) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
  have result : Updated (buffers a) (bytes a s) (bytes a t) ((Write.mk d 8 n).apply m) :=
    store.symm ▸ c.view.modify e.geometry fit bound
  exact ⟨result.view,c.spill.keep (fun i hi => result.word e.geometry ((save_cell e i hi).read))⟩

end Quic.StreamNew.RISCV64
