import Proofs.QuicOnOpenStreamX86Header

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem conn_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 28 + 5 + (-46513) = (buffers a).lookup := by
  have h := call_target e e.link.conn (-46480) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.lookup.symm

theorem conn_canonical (e : Loaded load a) : canonical a.b.lookup = true := by
  let image := (a.b.connBuffers os.profile).code os.profile .connection
  have ok : image ∈ a.b.images os.profile := by
    simp [Buffers.images,StreamNew.Registered.Buffers.images,image]
  have size : 0 < image.size := by
    simp only [image,Lookup.Buffers.code,StreamNew.Registered.Buffers.code]
    cases os <;> decide +kernel
  exact (e.executable _ ⟨image,ok,by
    change image.Contains image.base
    unfold Region.Contains
    omega⟩).2

theorem create_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 84 + 5 + (-841) = (buffers a).create := by
  have h := call_target e e.link.create (-752) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.create.symm

theorem create_canonical (e : Loaded load a) : canonical a.b.create = true := by
  let image := (a.b.newBuffers os.profile).code os.profile
  have ok : image ∈ a.b.images os.profile := by
    simp [Buffers.images,StreamNew.Registered.Buffers.images,image]
  have size : 0 < image.size := by
    simp only [image,Lookup.Buffers.code,StreamNew.Registered.Buffers.code]
    cases os <;> decide +kernel
  exact (e.executable _ ⟨image,ok,by
    change image.Contains image.base
    unfold Region.Contains
    omega⟩).2

theorem assign_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 101 + 5 + (-218) = (buffers a).assign := by
  have h := call_target e e.link.assign (-112) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.assign.symm

theorem assign_canonical (e : Loaded load a) : canonical a.b.assign = true := by
  let image := Region.mk a.b.assign (AssignIDs.fetchExtent os.profile)
  have ok : image ∈ a.b.images os.profile := by
    simp [Buffers.images,StreamNew.Registered.Buffers.images,image]
  have size : 0 < image.size := by
    simp only [image,Lookup.Buffers.code,StreamNew.Registered.Buffers.code]
    cases os <;> decide +kernel
  exact (e.executable _ ⟨image,ok,by
    change image.Contains image.base
    unfold Region.Contains
    omega⟩).2

theorem action_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 141 + 5 + (-46818) = (buffers a).action := by
  have h := call_target e e.link.action (-46672) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.action.symm

theorem action_canonical (e : Loaded load a) : canonical a.b.action = true := by
  let image := Region.mk a.b.action (actionImage os.profile).length
  have ok : image ∈ a.b.images os.profile := by
    simp [Buffers.images,StreamNew.Registered.Buffers.images,image]
  have size : 0 < image.size := by
    simp only [image,Lookup.Buffers.code,StreamNew.Registered.Buffers.code]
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
  have sz : Registered.frame os.profile = 88 := by cases os <;> rfl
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
    have above : (saveBase (buffers a)).toNat = (frameBase (buffers a)).toNat + 72 := by
      have := e.geometry.fp_nat
      have lo := e.geometry.below
      have size : Registered.frame os.profile = 88 := by cases os <;> rfl
      unfold writable at lo
      unfold saveBase
      rw [frame_eq _ os]
      simp only [buffers, BitVec.toNat_add, show (72 : Address).toNat = 72 by rfl]
      omega
    omega
  · rw [mem,wordPreserved _ _ _ _ (by omega)]; exact c.event
  · rw [read_word _ _ cell.fit,mem,wordWritten]

end Quic.OnOpenStream.X86_64
