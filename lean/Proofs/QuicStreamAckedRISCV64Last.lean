import Proofs.QuicStreamAckedRISCV64Probe
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def lastTrace (p : Buffers) (q : Nat) : List Event :=
  [event p 116 [(.read,ptr p q + 288,8)],event p 120]

theorem lastSafe (g : Geometry .linuxRV p) {q : Nat} (fit : q+352 ≤ p.extent) :
    ∀ ev ∈ lastTrace p q, allowed .linuxRV p ev := by
  intro ev mem
  simp only [lastTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 116 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 288 8 (by decide) (by decide))
  · apply siteBound g 120 (by decide); simp

theorem last_run (e : Loaded l a) {r : Interval} {v : Address}
    (h : Checkpoint a s r 116) (value : readWord (arena a s) ((input a).stream+288) = v)
    : ∃ t, Steps (buffers a).entry (lastTrace (buffers a) (input a).stream) s t ∧
      Checkpoint a t r (if r.start < v then 124 else 146) ∧ arena a t = arena a s ∧
      HasWord t 12 v := by
  let p := buffers a
  have get := (field_word (s := s) e (u := arena a s) (fun _ _ => rfl) 288 (by decide)).trans value
  have base : p.entry = l.actualEntry := buffer_entry e
  have start : At (a := a) l s 116 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 116 s 12 v
  have first : Steps l.actualEntry [event p 116 [(.read,streamPtr a + 288,8)]] s u ∧
      At (a := a) l u 120 := by
    obtain ⟨rd,_,fit⟩ := ram_scope e (d := 288) (by decide) (by decide)
    have run := one_load8 (src := 8) (dst := 12) e start (by decide) (by decide) (by decide)
      _ h.ptr 288 rfl (streamPtr a + 288) rfl rd
    dsimp only at run
    have obs : observe (address l.actualEntry 116) 116 s =
        event p 116 [(.read,streamPtr a + 288,8)] := by
      have eq : s.regs.get? .x8 = some (streamPtr a) := h.ptr
      have ptr : reg s .x8 = streamPtr a := by rw [reg,eq]; rfl
      unfold event; rw [base]; simp only [observe,ptr]
    have low : wordAt (bytes a s) (streamPtr a + 288) = v := get
    rw [obs,mappedWord (v := streamPtr a + 288) fit (show bytes a s = bytes a s from rfl),low] at run
    exact run
  have low : HasWord u 12 v := word_set (by decide) _
  have left : HasWord u 19 r.start := regStep_keeps h.start (by decide) (by decide) (by decide)
  have step := one_branch (lhs := 19) (rhs := 12) (target := 146) e first.2 (by decide)
    .ge 26 r.start v (by decide) (by decide) left low rfl (pc_relative _ _ rfl) (by decide)
  have obs : observe (address l.actualEntry 120) 120 u = event p 120 := by
    unfold event; rw [base];rfl
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at step
  rw [obs] at step
  by_cases eq : v.toNat ≤ r.start.toNat <;>
    simp only [eq,decide_true,decide_false,Bool.false_eq_true,if_false,if_true] at step
  · obtain ⟨run,next⟩ := step
    have path := first.1.append run
    rw [← base] at path next
    refine ⟨_,path,⟨⟨⟨jump_keeps (regStep_keeps h.sp (by decide) (by decide) (by decide))
      (by decide) (by decide),next.frame,h.saved,h.writes⟩,
      jump_keeps (regStep_keeps h.state (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps h.ptr (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps h.start (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps h.stop (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      ?_,h.scratch.regStep.jumpStep,h.packet⟩,rfl,jump_keeps low (by decide) (by decide)⟩
    have loc := next.pc
    rw [← base] at loc
    rw [if_neg (by bv_omega)]
    exact loc
  · obtain ⟨run,next⟩ := step
    have path := first.1.append run
    rw [← base] at path next
    refine ⟨_,path,⟨⟨⟨skip_keeps (regStep_keeps h.sp (by decide) (by decide) (by decide))
      (by decide) (by decide),next.frame,h.saved,h.writes⟩,
      skip_keeps (regStep_keeps h.state (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps h.ptr (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps h.start (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps h.stop (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      ?_,h.scratch.regStep.skipStep,h.packet⟩,rfl,skip_keeps low (by decide) (by decide)⟩
    have loc := next.pc
    rw [← base] at loc
    rw [if_pos (by bv_omega)]
    exact loc

end Quic.StreamAcked.RISCV64
