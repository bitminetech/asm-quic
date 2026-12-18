import Proofs.QuicOnStreamWriteX86Connect

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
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

theorem lookup_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 29 + 5 + (-46626) = (buffers a).lookup := by
  have h := call_target e e.link.lookup (-46592) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.lookup.symm

theorem lookup_canonical (e : Loaded load a) : canonical a.b.lookup = true := by
  let image := (a.b.lookupBuffers os.profile).code os.profile .stream
  have ok : image ∈ a.b.images os.profile := by
    simp [Buffers.images,image]
  have size : 0 < image.size := by
    simp only [image,Buffers.allocCode,Buffers.copyCode,Lookup.Buffers.code,StreamResetLocal.Registered.Buffers.code]
    cases os <;> decide +kernel
  exact (e.executable _ ⟨image,ok,by
    change image.Contains image.base
    unfold Region.Contains
    omega⟩).2

theorem alloc_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 154 + 5 + (-47951) = (buffers a).alloc := by
  have h := call_target e e.link.alloc (-47792) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.alloc.symm

theorem alloc_canonical (e : Loaded load a) : canonical a.b.alloc = true := by
  let image := a.b.allocCode os.profile
  have ok : image ∈ a.b.images os.profile := by
    simp [Buffers.images,image]
  have size : 0 < image.size := by
    simp only [image,Buffers.allocCode,Buffers.copyCode,Lookup.Buffers.code,StreamResetLocal.Registered.Buffers.code]
    cases os <;> decide +kernel
  exact (e.executable _ ⟨image,ok,by
    change image.Contains image.base
    unfold Region.Contains
    omega⟩).2

theorem copy_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 210 + 5 + (-48119) = (buffers a).copy := by
  have h := call_target e e.link.copy (-47904) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.copy.symm

theorem copy_canonical (e : Loaded load a) : canonical a.b.copy = true := by
  let image := a.b.copyCode os.profile
  have ok : image ∈ a.b.images os.profile := by
    simp [Buffers.images,image]
  have size : 0 < image.size := by
    simp only [image,Buffers.allocCode,Buffers.copyCode,Lookup.Buffers.code,StreamResetLocal.Registered.Buffers.code]
    cases os <;> decide +kernel
  exact (e.executable _ ⟨image,ok,by
    change image.Contains image.base
    unfold Region.Contains
    omega⟩).2

theorem reset_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 272 + 5 + (155) = (buffers a).reset := by
  have h := call_target e e.link.reset (432) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.reset.symm

theorem reset_canonical (e : Loaded load a) : canonical a.b.reset = true := by
  let image := (a.b.resetBuffers os.profile).code os.profile
  have ok : image ∈ a.b.images os.profile := by
    simp [Buffers.images,image]
  have size : 0 < image.size := by
    simp only [image,Buffers.allocCode,Buffers.copyCode,Lookup.Buffers.code,StreamResetLocal.Registered.Buffers.code]
    cases os <;> decide +kernel
  exact (e.executable _ ⟨image,ok,by
    change image.Contains image.base
    unfold Region.Contains
    omega⟩).2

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
    wordAt (bytes t.mem) (frameBase (buffers a)) = (buffers a).event ∧
    t.mem.readSize .q (frameBase (buffers a)-8) = link ∧
    bytes t.mem = written (bytes s.mem) (frameBase (buffers a)-8) link := by
  rw [c.sp] at store
  obtain ⟨cell,below⟩ := nested_cell e
  obtain ⟨frame,mem⟩ := store_at e c.frame (.inr cell.write) store
  refine ⟨frame,?_,?_,?_,?_,mem⟩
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
  · rw [mem,wordPreserved _ _ _ _ (by omega)]; exact c.event
  · rw [read_word _ _ cell.fit,mem,wordWritten]

end Quic.OnStreamWrite.X86_64
