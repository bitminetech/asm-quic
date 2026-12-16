import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86PCCode
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

theorem PCStart.core (h : PCStart a s) (e : Loaded l a) (z : PCEnv a d) :
    PersistentCongestion.X86_64.Entry (d.load .persistent).actualEntry s := by
  let p := buffers a
  have g := e.geometry
  have bound := bound_calls e d
  have c : PersistentCongestion.X86_64.conn s = connection a := h.conn
  obtain ⟨area,extent⟩ := g.stackArgArea (initial_align e) _ (.inr rfl)
  have sp : s.regs.rsp = p.childSP os.profile := by rw [child_sp];exact h.sp
  have size : os.profile.stack = 8 := by cases os <;> rfl
  have stack := g.child_valid
  have room := g.child_area
  rw [size] at stack room
  refine ⟨h.child z,?_,h.running,h.stack_align e,z.installed.valid,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,(congrArg Prod.fst h.fixed).trans e.directionClear⟩
  · rw [destination bound];exact h.pc
  · rw [c];exact a.input.fullExtent g
  · rw [h.span_ptr];exact extent
  · refine ⟨?_,by rw [sp];exact stack⟩
    have := h.stack_align e
    omega
  · rw [c];exact a.input.apartCode g z.installed
  · rw [c,h.span_ptr];exact a.input.apartSlot g area
  · rw [c,sp];exact a.input.apartSlot g (g.stack_read room)
  · exact fun _ hi => (z.executable _ (address_inside _ z.installed.valid hi)).2
  · rw [c]
    exact fun _ hi => (e.readable _ (.inl (offset_in g.stateValid (a.input.connArea g) hi))).2
  · rw [h.span_ptr]
    exact fun _ hi => (e.readable _ (.inr (.inr (offset_in g.stackValid area hi)))).2
  · rw [sp]
    exact fun _ hi => (e.readable _ (.inr (.inr (stack_in (offset_in g.write_valid room hi))))).2
  · rw [h.link];exact canonical_code e 685 (by decide)

theorem PCStart.ret (h : PCStart a s) (e : Loaded l a) (d : Children l) :
    s.mem.readSize .q s.regs.rsp = continuation (d.load .persistent) := by
  rw [continuation_eq (bound_calls e d)]
  exact h.link

end Quic.DetectLoss.Machine.X86_64
