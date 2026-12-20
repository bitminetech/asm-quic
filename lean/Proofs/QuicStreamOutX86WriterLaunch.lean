import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86Staging

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {layout : WriterMap os.profile} {tag : Address}

theorem enterWriter (e : Loaded l a) (z : WriterImage a layout ring)
    (h : BeforeWriter a m q job sel tag s) :
    let t := invoke a.b .data s
    Path engine os.profile a.b [callEvent os.profile a.b .data] s t ∧
      AtWriter a m q job (stagedSlots a tag) t := by
  intro t
  have act := h.active
  have dest : canonical (a.b.child .frame) = true := by
    apply (z.executable _ _).2
    change _ ≤ _ ∧ _ < _ + (StreamFrame.Registered.fetchImage os.profile).length
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by cases os <;> decide)⟩
  have path := invokePath .data e act.frame act.pc act.live act.sp dest
  have top : childSP os.profile a.b = a.b.fp os.profile-8 := by
    rw [childSP,show os.profile.stack = 8 by cases os <;> rfl]
    rfl
  have sp : t.regs.rsp = childSP os.profile a.b := by
    change s.regs.rsp-8 = _
    rw [act.sp,top]
  have g := e.geometry
  have low : (childSP os.profile a.b).toNat + 8 ≤ (a.b.fp os.profile).toNat := by
    have bound := g.below
    have fs := g.fp_nat
    have st : os.profile.stack = 8 := by cases os <;> rfl
    rw [childSP,g.nested_sp,st]
    unfold writable depth at bound
    rw [st] at bound
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b .data) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    rw [st] at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b .data := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  have bank := h.bank.below hit low mem
  exact ⟨path,frame,bank,rfl,act.live,act.direction,sp,ret,h.arena,h.stream,h.request,h.packet,h.output,h.report⟩

def setupWriterLog (p : Profile) (b : Buffers) : List Event :=
  stageStreamLog p b ++
  stageConnectionLog p b ++
  stageCapacityLog p b ++
  stageArgumentsLog p b ++ [callEvent p b .data]

theorem prepareWriter (e : Loaded l a) (z : WriterImage a layout ring)
    (src : Selected a m q job sel s)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ tag v, let t := invoke a.b .data v
             BeforeWriter a m q job sel tag v ∧
             AtWriter a m q job (stagedSlots a tag) t ∧
             Path engine os.profile a.b (setupWriterLog os.profile a.b) s t ∧
             Scoped os.profile a.b (setupWriterLog os.profile a.b) := by
  obtain ⟨tag,u1,r1,h1,hf1⟩ := stageStream e src data
  obtain ⟨u2,r2,h2,hf2⟩ := stageConnection e h1 data
  obtain ⟨u3,r3,h3,hf3⟩ := stageCapacity e h2 data
  obtain ⟨v,r4,h4,hf4⟩ := stageArguments e h3 data
  obtain ⟨r5,h5⟩ := enterWriter e z h4
  exact ⟨tag,v,h4,h5,(((r1.append r2).append r3).append r4).append r5,
    (((hf1.append hf2).append hf3).append hf4).append (callScope e .data)⟩

end Quic.StreamOut.X86_64
