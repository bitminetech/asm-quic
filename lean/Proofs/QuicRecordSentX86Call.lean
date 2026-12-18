import Proofs.QuicRecordSentX86Connect

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem record_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 39 + 5 + (-92) = (buffers a).record := by
  have h := call_target e e.link.record (-48) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.record.symm

theorem record_canonical (e : Loaded load a) : canonical a.b.record = true := by
  exact (e.executable _ ⟨body os.profile a.b .record,
    List.getElem_mem _, body_entry os.profile a.b .record⟩).2

theorem copy_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 154 + 5 + (-42255) = (buffers a).copy := by
  have h := call_target e e.link.copy (-42096) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.copy.symm

theorem copy_canonical (e : Loaded load a) : canonical a.b.copy = true := by
  exact (e.executable _ ⟨body os.profile a.b .copy,
    List.getElem_mem _, body_entry os.profile a.b .copy⟩).2

theorem space_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 206 + 5 + (-2179) = (buffers a).space := by
  have h := call_target e e.link.space (-1968) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.space.symm

theorem space_canonical (e : Loaded load a) : canonical a.b.space = true := by
  exact (e.executable _ ⟨body os.profile a.b .space,
    List.getElem_mem _, body_entry os.profile a.b .space⟩).2

theorem timer_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 258 + 5 + (3353) = (buffers a).timer := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  have delta : (linkMap os.profile).entry + (3616) = (linkMap os.profile).timerEntry := by
    cases os <;> decide +kernel
  rw [entry,load.entryIdentity,e.incoming.1,e.located.timer,
    SetLossTimer.RFC9002.Registered.Load.base,e.link.slide,← e.link.timer,← delta]

  bv_omega

theorem timer_canonical (e : Loaded load a) : canonical a.b.timer = true := by
  exact (e.executable _ ⟨body os.profile a.b .timer,
    List.getElem_mem _, body_entry os.profile a.b .timer⟩).2

theorem nested_cell (e : Loaded load a) :
    Cell os.profile (buffers a) (frameBase (buffers a)-8) ∧
    (frameBase (buffers a)-8).toNat+8 = (frameBase (buffers a)).toNat := by
  have ok : os.profile.stack = 8 := by cases os <;> rfl
  have addr : frameBase (buffers a) - 8 = a.b.childSP os.profile := by
    rw [frame_eq _ os,Buffers.childSP,ok]
    rfl
  have region := e.geometry.nested
  have align := e.geometry.child_aligned
  have nat := e.geometry.child_nat
  rw [ok] at region align nat
  rw [addr,frame_eq _ os]
  have := e.geometry.fp_nat
  have lo := e.geometry.below
  have sz : Registered.frame os.profile = 72 := by cases os <;> rfl
  unfold writable at lo
  exact ⟨⟨Geometry.inStack region,region,subvalid e.geometry.scratch region,by omega⟩,by
    unfold buffers; omega⟩

theorem nested_return {m : Bytes} (e : Loaded load a) (c : Control a m s) (link : Address)
    (store : t.mem = s.mem.writeSize .q (s.regs.rsp-8) link) :
    Framed a t ∧ View (buffers a) (bytes t.mem) m ∧
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) ∧
    t.mem.readSize .q (frameBase (buffers a)-8) = link ∧
    bytes t.mem = written (bytes s.mem) (frameBase (buffers a)-8) link := by
  rw [c.sp] at store
  obtain ⟨cell,below⟩ := nested_cell e
  obtain ⟨frame,mem⟩ := store_at e c.frame (.inr cell.write) store
  refine ⟨frame,?_,?_,?_,mem⟩
  · rw [mem]; exact c.view.stack e.geometry cell.read _
  · rw [mem]
    intro j hj
    rw [wordPreserved]
    · exact c.spill j hj
    rw [save_address e _ hj]
    have above : (saveBase (buffers a)).toNat = (frameBase (buffers a)).toNat + 40 := by
      have := e.geometry.fp_nat
      have lo := e.geometry.below
      have size : Registered.frame os.profile = 72 := by cases os <;> rfl
      unfold writable at lo
      unfold saveBase
      rw [frame_eq _ os]
      simp only [buffers, BitVec.toNat_add, show (40 : Address).toNat = 40 by rfl]
      omega
    omega
  · rw [read_word _ _ cell.fit,mem,wordWritten]

end Quic.RecordSent.X86_64
