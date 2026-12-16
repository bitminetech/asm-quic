import Proofs.QuicStreamAckedSame
import Proofs.QuicStreamAckedRISCV64Last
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

open Quic.StreamAdvance (frontier bump)

def bumpTrace (p : Buffers) (q : Nat) (v stop : Address) : List Event :=
  if stop ≤ v then [event p 106] else
    [event p 106,event p 110 [(.write,ptr p q + 112,8)],event p 114]

theorem bumpSafe (g : Geometry .linuxRV p) {q : Nat} (fit : q+352 ≤ p.extent) (v stop : Address) :
    ∀ ev ∈ bumpTrace p q v stop, allowed .linuxRV p ev := by
  intro ev mem
  unfold bumpTrace at mem
  split at mem
  · simp only [List.mem_singleton] at mem; subst ev; apply siteBound g 106 (by decide);simp
  simp only [bumpTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 106 (by decide); simp
  · apply siteBound g 110 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (fieldScope g fit 112 8 (by decide) (by decide))
  · apply siteBound g 114 (by decide); simp

theorem bump_run (e : Loaded l a) {r : Interval} {v : Address}
    {m : Bytes} (h : Checkpoint a s r 106) (value : HasWord s 12 v)
    (view : View (buffers a) (arena a s) m) (atF : frontier (input a).stream m = v) :
    ∃ t, Steps (buffers a).entry (bumpTrace (buffers a) (input a).stream v r.stop) s t ∧
      Checkpoint a t r 170 ∧ View (buffers a) (arena a t)
        ((bump (input a).stream (if v ≤ r.stop then r.stop else v)).apply m) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have start : At (a := a) l s 106 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  have step := one_branch (lhs := 12) (rhs := 20) (target := 170) e start (by decide)
    .ge 64 v r.stop (by decide) (by decide) value h.stop rfl (pc_relative _ _ rfl) (by decide)
  have obs : observe (address l.actualEntry 106) 106 s = event p 106 := by
    unfold event; rw [base];rfl
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at step
  rw [obs] at step
  by_cases le : r.stop ≤ v
  · have cond : r.stop.toNat ≤ v.toNat := le
    simp only [cond,decide_true,if_true] at step
    obtain ⟨run,next⟩ := step
    rw [← base] at run next
    rw [bumpTrace,if_pos le]
    have loc := next.pc
    rw [← base] at loc
    refine ⟨_,run,⟨⟨⟨jump_keeps h.sp (by decide) (by decide),next.frame,h.saved,h.writes⟩,
      jump_keeps h.state (by decide) (by decide),jump_keeps h.ptr (by decide) (by decide),
      jump_keeps h.start (by decide) (by decide),jump_keeps h.stop (by decide) (by decide)⟩,
      loc,h.scratch.jumpStep,h.packet⟩,?_⟩
    have eq : (if v ≤ r.stop then r.stop else v) = v := by split <;> bv_omega
    rw [eq,← atF,same_frontier]
    exact view
  · have cond : ¬ r.stop.toNat ≤ v.toNat := le
    simp only [cond,decide_false,Bool.false_eq_true,if_false] at step
    obtain ⟨run,next⟩ := step
    let u := skipStep l.actualEntry 106 s
    obtain ⟨_,grant,fit⟩ := ram_scope e (d := 112) (by decide) (by decide)
    have g : canWrite p (streamPtr a + 112) 8 := grant
    have store := one_store8 (off := 110) (s := u) (base := 8) (src := 20) e next (by decide) (by decide) (by decide)
      (streamPtr a) r.stop (streamPtr a + 112) (skip_keeps h.ptr (by decide) (by decide))
      (skip_keeps h.stop (by decide) (by decide)) 112 rfl rfl g g.2.1
    have op : observe (address l.actualEntry 110) 110 u =
        event p 110 [(.write,streamPtr a + 112,8)] := by
      have ptr : u.regs.get? .x8 = some (streamPtr a) :=
        skip_keeps h.ptr (by decide) (by decide)
      have eq : reg u .x8 = streamPtr a := by rw [reg,ptr];rfl
      unfold event; rw [base];simp only [observe,eq]
    obtain ⟨write,atJump⟩ := store
    change Steps _ [observe (address l.actualEntry 110) 110 u] u _ at write
    rw [op] at write
    obtain ⟨jump,after⟩ := one_jal (off := 114) (dest := 170) e atJump (by decide) 56 rfl
      (pc_relative _ _ rfl) (by decide)
    have endOp (z : RAMMachine) : observe (address l.actualEntry 114) 114 z = event p 114 := by
      unfold event;rw [base];rfl
    rw [endOp] at jump
    have path := run.append (write.append jump)
    have mem := storeBytes (s := u) (v := streamPtr a + 112) e fit g 110 r.stop
      (show bytes a u = bytes a s from rfl)
    have loc := after.pc
    have fixed := after.frame
    conv at path => arg 1; rw [← base]
    have pc : Located a (jumpStep l.actualEntry 114 (storeStep l.actualEntry 110 u (a.physical (streamPtr a + 112)) 8 (r.stop.setWidth (8*8))) (address l.actualEntry 170)) 170 := by
      unfold Located;rw [base];exact loc
    rw [bumpTrace,if_neg le]
    obtain ⟨w,out⟩ := write_field e (bytes a s) 112 (by decide) r.stop
    refine ⟨_,path,⟨⟨⟨jump_keeps (store_keeps (skip_keeps h.sp (by decide) (by decide))
      (by decide) (by decide)) (by decide) (by decide),fixed,?_,?_⟩,
      jump_keeps (store_keeps (skip_keeps h.state (by decide) (by decide))
        (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (store_keeps (skip_keeps h.ptr (by decide) (by decide))
        (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (store_keeps (skip_keeps h.start (by decide) (by decide))
        (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (store_keeps (skip_keeps h.stop (by decide) (by decide))
        (by decide) (by decide)) (by decide) (by decide)⟩,
      pc,h.scratch.skipStep.storeStep.jumpStep,?_⟩,?_⟩
    · exact mem.symm ▸ h.saved.stateWrite e.geometry w
    · exact mem.symm ▸ h.writes.trans (w.weaken fun _ => Or.inl)
    · exact mem.symm ▸ h.packet.stateWrite e.geometry w
    · rw [if_pos (by bv_omega : v ≤ r.stop)]
      change View _ (stateBytes (bytes a (storeStep l.actualEntry 110 u (a.physical (streamPtr a + 112))
        8 (r.stop.setWidth (8*8)))) p) _
      rw [mem]
      exact View.trans (show View p _ ((bump (input a).stream r.stop).apply (arena a s)) from
        fun i _ => congrFun out i) (view.write _)

end Quic.StreamAcked.RISCV64
