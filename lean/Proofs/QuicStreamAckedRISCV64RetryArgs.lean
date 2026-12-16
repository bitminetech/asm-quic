import Proofs.QuicStreamAckedRISCV64MoveInvoke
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

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

theorem Aux.putReg (h : Aux s) (r : Register) (v : RegisterType r) :
    Aux (put s r v) := by
  intro q member
  by_cases test : q = r
  · subst q
    rw [read_put];rfl
  · rw [read_put_other _ _ _ _ test]
    exact h q member

theorem Aux.regStep {base : Address} {off n : Nat} {v : Address} (h : Aux s) :
    Aux (regStep base off s n v) :=
  ((h.putReg _ _).putReg _ _).putReg _ _

theorem Aux.storeStep {base dest : Address} {off w : Nat} {v : BitVec (8*w)} (h : Aux s) :
    Aux (storeStep base off s dest w v) := by
  unfold Quic.StreamAcked.RISCV64.storeStep
  apply Aux.putReg
  intro q member
  rw [patch_regs]
  exact h.putReg .nextPC _ q member

structure LossArgs (a : Invocation) (s : RAMMachine) (r : Interval) : Prop
    extends Control a s where
  pc : Located a s (callOffset .retry)
  stateArg : HasWord s 10 (streamPtr a)
  requestArg : HasWord s 11 ((buffers a).arg .linuxRV)
  aux : Aux s
  packet : Packed (buffers a) (bytes a s) r 0

def retryTrace (p : Buffers) : List Event :=
  [event p 154,
   event p 156 [(.write,slot p 80,8)],
   event p 158 [(.write,slot p 88,8)],
   event p 160 [(.write,slot p 96,8)],
   event p 162]

theorem retrySafe (g : Geometry .linuxRV p) :
    ∀ ev ∈ retryTrace p, allowed .linuxRV p ev := by
  intro ev mem
  simp only [retryTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 154 (by decide);simp
  · apply siteBound g 156 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 80 8 (by decide) (by decide))
  · apply siteBound g 158 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 88 8 (by decide) (by decide))
  · apply siteBound g 160 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 96 8 (by decide) (by decide))
  · apply siteBound g 162 (by decide);simp

theorem retry_args (e : Loaded l a) (h : Moved a true s r) :
    ∃ t, Steps (buffers a).entry (retryTrace (buffers a)) s t ∧
      LossArgs a t r ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  obtain ⟨packet,saved,writes⟩ := pack_spec e.geometry h.saved r 0
  have base : p.entry = l.actualEntry := buffer_entry e
  have atSite : At (a := a) l s 154 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  let m1 := written (bytes a s) (slot p 80) r.start
  let m2 := written m1 (slot p 88) r.stop
  obtain ⟨s154,run154,pc154,m154,r154,w154_2,w154_10,w154_19,w154_20⟩ :
      ∃ u, Steps l.actualEntry [event p 154] s u ∧
        At (a := a) l u 156 ∧ bytes a u = bytes a s ∧ Aux u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (streamPtr a) ∧
        HasWord u 19 (r.start) ∧
        HasWord u 20 (r.stop) := by
    have step := one_add (lhs := 0) (rhs := 8) (dst := 10) e atSite (by decide) (by decide)
      (by decide) (by decide) 0 _ rfl h.ptr rfl
    dsimp only at step
    rw [show (0 : Address) + streamPtr a = streamPtr a by simp] at step
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 154) 154 s = event p 154 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,rfl, h.aux.regStep,
      regStep_keeps h.sp (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps h.start (by decide) (by decide) (by decide),
      regStep_keeps h.stop (by decide) (by decide) (by decide)⟩
  obtain ⟨s156,run156,pc156,m156,r156,w156_2,w156_10,w156_20⟩ :
      ∃ u, Steps l.actualEntry [event p 156 [(.write,slot p 80,8)]] s154 u ∧
        At (a := a) l u 158 ∧ bytes a u = m1 ∧ Aux u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (streamPtr a) ∧
        HasWord u 20 (r.stop) := by
    have grant := (stackScope e 80 (by decide) (by decide)).2
    have step := one_store8 (base := 2) (src := 19) e pc154 (by decide) (by decide) (by decide)
      (frame p) (r.start) (slot p 80) w154_2 w154_19 80 rfl rfl grant grant.2.1
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 156) 156 s154 = event p 156 [(.write,slot p 80,8)] := by
      unfold event
      rw [base]
      have atPtr : s154.regs.get? .x2 = some (frame p) := w154_2
      have addr : reg s154 .x2 = frame p := by rw [reg,atPtr]; rfl
      simp only [observe,addr]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,storeBytes e (stackFit e.geometry (d := 80) (by decide)).2.2 grant 156 (r.start) m154, r154.storeStep,
      store_keeps w154_2 (by decide) (by decide),
      store_keeps w154_10 (by decide) (by decide),
      store_keeps w154_20 (by decide) (by decide)⟩
  obtain ⟨s158,run158,pc158,m158,r158,w158_2,w158_10⟩ :
      ∃ u, Steps l.actualEntry [event p 158 [(.write,slot p 88,8)]] s156 u ∧
        At (a := a) l u 160 ∧ bytes a u = m2 ∧ Aux u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (streamPtr a) := by
    have grant := (stackScope e 88 (by decide) (by decide)).2
    have step := one_store8 (base := 2) (src := 20) e pc156 (by decide) (by decide) (by decide)
      (frame p) (r.stop) (slot p 88) w156_2 w156_20 88 rfl rfl grant grant.2.1
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 158) 158 s156 = event p 158 [(.write,slot p 88,8)] := by
      unfold event
      rw [base]
      have atPtr : s156.regs.get? .x2 = some (frame p) := w156_2
      have addr : reg s156 .x2 = frame p := by rw [reg,atPtr]; rfl
      simp only [observe,addr]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,storeBytes e (stackFit e.geometry (d := 88) (by decide)).2.2 grant 158 (r.stop) m156, r156.storeStep,
      store_keeps w156_2 (by decide) (by decide),
      store_keeps w156_10 (by decide) (by decide)⟩
  obtain ⟨s160,run160,pc160,m160,r160,w160_2,w160_10⟩ :
      ∃ u, Steps l.actualEntry [event p 160 [(.write,slot p 96,8)]] s158 u ∧
        At (a := a) l u 162 ∧ bytes a u = pack p (bytes a s) r 0 ∧ Aux u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (streamPtr a) := by
    have grant := (stackScope e 96 (by decide) (by decide)).2
    have step := one_store8 (base := 2) (src := 0) e pc158 (by decide) (by decide) (by decide)
      (frame p) (0) (slot p 96) w158_2 rfl 96 rfl rfl grant grant.2.1
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 160) 160 s158 = event p 160 [(.write,slot p 96,8)] := by
      unfold event
      rw [base]
      have atPtr : s158.regs.get? .x2 = some (frame p) := w158_2
      have addr : reg s158 .x2 = frame p := by rw [reg,atPtr]; rfl
      simp only [observe,addr]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,storeBytes e (stackFit e.geometry (d := 96) (by decide)).2.2 grant 160 (0) m158, r158.storeStep,
      store_keeps w158_2 (by decide) (by decide),
      store_keeps w158_10 (by decide) (by decide)⟩
  obtain ⟨s162,run162,pc162,m162,r162,w162_2,w162_10,w162_11⟩ :
      ∃ u, Steps l.actualEntry [event p 162] s160 u ∧
        At (a := a) l u 164 ∧ bytes a u = pack p (bytes a s) r 0 ∧ Aux u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (streamPtr a) ∧
        HasWord u 11 (slot p 80) := by
    have step := one_addi (src := 2) (dst := 11) e pc160 (by decide) (by decide) (by decide) _ w160_2 80 rfl
    obtain ⟨ran,hNext⟩ := step
    have obs : observe (address l.actualEntry 162) 162 s160 = event p 162 := by
      unfold event; rw [base]; rfl
    rw [obs] at ran
    exact ⟨_,ran,hNext,m160, r160.regStep,
      regStep_keeps w160_2 (by decide) (by decide) (by decide),
      regStep_keeps w160_10 (by decide) (by decide) (by decide),
      word_set (by decide) _⟩
  have path := run154.append (run156.append (run158.append (run160.append (run162))))
  rw [← base] at path
  refine ⟨s162,path,⟨⟨w162_2,pc162.frame,?_,?_⟩,?_,w162_10,w162_11,r162,?_⟩,?_⟩
  · rw [m162]; exact saved
  · rw [m162]; exact h.writes.trans (writes.weaken fun _ => Or.inr)
  · unfold Located; rw [buffer_entry e]; exact pc162.pc
  · rw [m162]; exact packet
  · unfold arena; rw [m162]; exact writes.state e.geometry

end Quic.StreamAcked.RISCV64
