import Proofs.QuicSegmentAddX86Stage


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem alloc_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 162 + 5 + (-50359) = (buffers a).alloc := by
  have h := call_target e e.link.alloc (-50192) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc,BitVec.add_assoc]
  exact h.trans e.located.alloc.symm

theorem alloc_canonical (e : Loaded load a) : canonical a.b.alloc = true := by
  let image := a.b.allocCode os.profile
  have ok : image ∈ a.b.images os.profile := by
    simp [Buffers.images,image]
  have size : 0 < image.size := by
    simp only [image,Buffers.allocCode]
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
  have sz : Registered.frame os.profile = 104 := by cases os <;> rfl
  unfold writable at lo
  exact ⟨⟨Geometry.inStack region,region,subvalid e.geometry.scratch region,by omega⟩,by
    unfold buffers; omega⟩

structure InCall (a : Invocation os) (s : Cpu) (m : Bytes) (g : Gap) : Prop where
  ready : AllocReady a s
  stage : Staged os.profile a.b (bytes s.mem) m g
  bank : Bank a (bytes s.mem)
  locals : Locals a s g
  out : s.regs.rbx = a.b.outcome
  state : s.regs.r15 = a.b.state
  limit : s.regs.r14 = BitVec.ofNat 64 a.x.request.stop
  position : s.regs.r12 = BitVec.ofNat 64 g.start
  source : s.regs.r13 = a.b.data + BitVec.ofNat 64 (a.x.request.source g.start)
  link : s.regs.rbp = a.b.state + BitVec.ofNat 64 (g.link)
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial

theorem nestedData (e : Loaded load a) {g : Gap} {m : Bytes} (d : Packed a s m g)
    (w : Address) (store : t.mem = s.mem.writeSize .q (frameBase a.b-8) w) :
    Framed a t ∧ Staged os.profile a.b (bytes t.mem) m g ∧ Bank a (bytes t.mem) ∧
      Locals a t g ∧ t.mem.readSize .q (frameBase a.b-8) = w := by
  obtain ⟨cell,below⟩ := nested_cell e
  obtain ⟨f,eq⟩ := store_at e d.iter.active.atPC.frame (.inr (.inr cell.write)) store
  unfold buffers at below
  have addr (i : Nat) (fit : i + 8 ≤ 104) :
      (frameBase a.b + BitVec.ofNat 64 i).toNat = (frameBase a.b).toNat+i := by
    rw [frame_eq _ os]
    exact HeapAlloc.Registered.offset_nat e.geometry.frameValid (d := i) (w := 8) (by cases os <;> exact fit) (by decide)
  have keep (v : Address) (lo : (frameBase a.b).toNat ≤ v.toNat) :
      wordAt (bytes t.mem) v = wordAt (bytes s.mem) v := by
    rw [eq,wordPreserved _ _ _ _ (.inl (Nat.le_trans (Nat.le_of_eq below) lo))]
  have view : View a.b (bytes s.mem) (bytes s.mem) := fun _ _ => rfl
  have kept := (view.stack e.geometry cell.read w).region e.geometry.state (by simp)
  refine ⟨f,⟨d.stage.heap,?_,?_,d.stage.fits⟩,?_,⟨?_,?_⟩,?_⟩
  · rw [eq]
    exact fun i hi => (kept i hi).trans (d.stage.state i hi)
  · rw [keep _ (by rw [requestAddr];rw [show (frameBase a.b + 32).toNat = _ from addr 32 (by decide)];omega)]
    exact d.stage.amount
  · intro i hi
    rw [keep]
    · exact d.iter.active.bank i hi
    · have pos := save_address e i hi
      unfold buffers at pos
      unfold saveBase at pos ⊢
      rw [pos,show (frameBase a.b + 56).toNat = _ from addr 56 (by decide)]
      omega
  · rw [keep _ (by rw [show (frameBase a.b + 16).toNat = _ from addr 16 (by decide)];omega)]
    exact d.locals.successor
  · rw [keep _ (by rw [show (frameBase a.b + 24).toNat = _ from addr 24 (by decide)];omega)]
    exact d.locals.stop
  · rw [read_word _ _ cell.fit]
    exact (congrArg (fun mem => wordAt mem (frameBase a.b-8)) eq).trans (wordWritten _ _ _)

end Quic.SegmentAdd.X86_64
