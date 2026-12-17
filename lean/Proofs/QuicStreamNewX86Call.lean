import Proofs.QuicStreamNewX86Stage
import Proofs.QuicStreamNewSpill

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem wrapper_bytes (e : Loaded load a) (f : Framed a s) :
    readsImage s.mem.read (buffers a).entry (fetchImage os.profile) := by
  have img : fetchImage os.profile = x86Image := by cases os <;> rfl
  rw [img]
  exact Framed.image e f

theorem lookup_code (e : Loaded load a) (f : Framed a s) :
    LookupCode os.profile (buffers a) load a.calls s.mem.read
      (fun v n => ∀ i, i < n → a.executable (v + BitVec.ofNat 64 i))
      (frameBase (buffers a)) (inputCell (buffers a)) (outputCell (buffers a)) := by
  refine ⟨e.geometry,e.link,e.incoming.1,congrArg (·.actualEntry) e.caller,
    wrapper_bytes e f,?_,by cases os <;> rfl,by cases os <;> rfl,(outputCell_fit e).read⟩
  intro v n ok i hi
  have image := Part.member .wrapper os.profile (buffers a)
  exact (e.codeExecutable _ image _
    (Quic.HeapAlloc.Registered.offset_in (e.geometry.codeValid _ image) ok hi)).1

theorem cells_apart (e : Loaded load a) :
    (Region.mk (outputCell (buffers a)) 8).Disjoint ⟨inputCell (buffers a),8⟩ := by
  have valid := (outputCell_fit e).fit
  have lo := e.geometry.stackNonWrapping
  rw [(sizes os (buffers a)).stack] at lo
  intro v x y
  unfold Region.Contains at x y
  dsimp only at x y
  have high : (inputCell (buffers a)).toNat + 8 = (outputCell (buffers a)).toNat := by
    unfold inputCell outputCell frameBase
    bv_omega
  omega

variable {m : Bytes}

theorem nested_slot (e : Loaded load a) :
    Cell os.profile (buffers a) ((buffers a).sp - 112) := by
  have eq : (buffers a).sp - 112 = (buffers a).stackBase os.profile + BitVec.ofNat 64 0 := by
    unfold Buffers.stackBase
    rw [(sizes os (buffers a)).stack]
    bv_omega
  rw [eq]
  exact frame_cell e (by decide) (by decide)

theorem nested_return (e : Loaded load a) (c : Control a m s) (link : Address)
    (store : t.mem = s.mem.writeSize .q (s.regs.rsp - 8) link) :
    Framed a t ∧ View (buffers a) (bytes t.mem) m ∧
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
    t.mem.readSize .q (s.regs.rsp - 8) = link ∧
    readLE (bytes t.mem) (inputCell (buffers a)).toNat 8 =
      readLE (bytes s.mem) (inputCell (buffers a)).toNat 8 := by
  let p := buffers a
  have stack : s.regs.rsp - 8 = p.sp - 112 := by
    rw [c.sp]; unfold frameBase; unfold p; bv_omega
  rw [stack] at store ⊢
  have cell := nested_slot e
  obtain ⟨frame,mem⟩ := store_at e c.frame (Or.inr cell.write) store
  refine ⟨frame,?_,?_,?_,?_⟩
  · rw [mem]; exact c.view.stack e.geometry cell.read _
  · rw [mem]
    have eq : p.sp - 112 = p.stackBase os.profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [(sizes os p).stack]
      bv_omega
    rw [eq]
    exact free_cell e (by decide) (by decide) c.spill _
  · rw [read_word _ _ cell.fit,mem,wordWritten]
  · rw [mem]
    have lo : (p.sp - 112).toNat + 8 ≤ (inputCell p).toNat := by
      have bound : 112 ≤ p.sp.toNat := by
        have := e.geometry.stackNonWrapping
        rw [(sizes os p).stack] at this
        exact Nat.le_trans (by decide : 112 ≤ 112) this
      unfold inputCell frameBase
      bv_omega
    apply Quic.StreamDropRx.readLE_agree
    intro i hi
    unfold written Write.apply
    dsimp only
    rw [if_neg (fun hit => Nat.not_lt_of_ge (Nat.le_trans lo (Nat.le_add_right _ _)) hit.2)]

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem alloc_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 59 + 5 + (-45568) = (buffers a).allocEntry := by
  have h := call_target e e.link.alloc (-45504) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h

theorem conn_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 108 + 5 + (-45345) = (buffers a).connEntry := by
  have h := call_target e e.link.conn (-45232) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h

theorem index_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 236 + 5 + (-45377) = (buffers a).indexEntry := by
  have h := call_target e e.link.index (-45136) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h

variable {d n : Nat}

theorem Control.stored (c : Control a m s) (e : Loaded load a)
    (fit : d + 8 ≤ (buffers a).extent) (bound : n < 2^64)
    (store : bytes t.mem = written (bytes s.mem) (ptr (buffers a) d) (BitVec.ofNat 64 n)) :
    View (buffers a) (bytes t.mem) ((Write.mk d 8 n).apply m) ∧
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
  have result : Updated (buffers a) (bytes s.mem) (bytes t.mem) ((Write.mk d 8 n).apply m) :=
    store.symm ▸ c.view.modify e.geometry fit bound
  exact ⟨result.view,c.spill.keep (fun i hi => result.word e.geometry ((save_cell e i hi).read))⟩

end Quic.StreamNew.X86_64
