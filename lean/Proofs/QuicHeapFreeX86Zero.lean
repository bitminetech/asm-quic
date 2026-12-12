import Proofs.QuicHeapFreeX86Control

set_option maxRecDepth 3500
set_option maxHeartbeats 1200000
namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered
open Quic.Put24.Contract (Load)
open Quic.HeapAlloc.Registered (inside_offset)

def plain (p : Buffers) (off : Nat) : Event := ⟨addr p.entry off, width off, []⟩

theorem code_fits {p : Buffers} (l : Leases p image.length 8) {off : Nat} (site : off ∈ sites) :
    inside ⟨p.entry, image.length⟩ (addr p.entry off) (width off) := by
  have bounds : ∀ off ∈ sites, off + width off ≤ image.length ∧ 0 < width off := by decide +kernel
  exact inside_offset (l.valid _ (by simp)) (bounds off site).1 (bounds off site).2

theorem return_outside {os : OS} {load : Load os.profile} {a : Invocation}
    (e : LoadedEntry load a) {off : Nat} (site : off ∈ sites) :
    returnPC load ≠ addr load.actualEntry off := by
  rintro eq
  obtain ⟨_, _, _, _, ret, _, _, _⟩ := e.linked
  have loc := code_fits e.leases site
  have bounds : ∀ off ∈ sites, 0 < width off := by decide +kernel
  have within : (Region.mk load.actualEntry image.length).Contains (returnPC load) := by
    rw [eq]
    exact ⟨loc.1, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (bounds off site)) loc.2⟩
  exact e.leases.returnOutside (ret.symm ▸ within)

theorem plain_event {p : Buffers} (l : Leases p image.length 8) {off : Nat} (site : off ∈ sites) :
    permitted p image.length 8 (plain p off) := ⟨code_fits l site, by simp [plain]⟩

theorem offset_event {p : Buffers} (l : Leases p image.length 8) :
    permitted p image.length 8 ⟨addr p.entry 0, 3, [(.read, p.offset, 8)]⟩ := by
  refine ⟨code_fits l (off := 0) (by decide), ?_⟩
  intro op hit
  rw [List.mem_singleton] at hit
  subst op
  exact Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)

theorem stack_event {p : Buffers} (l : Leases p image.length 8) :
    permitted p image.length 8 ⟨addr p.entry 207, 1, [(.read, p.stack, 8)]⟩ := by
  refine ⟨code_fits l (off := 207) (by decide), ?_⟩
  intro op hit
  rw [List.mem_singleton] at hit
  subst op
  exact Or.inr (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)

def zeroTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 0, 3, [(.read, p.offset, 8)]⟩, plain p 3, plain p 6,
   plain p 205, ⟨addr p.entry 207, 1, [(.read, p.stack, 8)]⟩]

set_option maxHeartbeats 900000 in
theorem zero_execution {os : OS} {load : Load os.profile} {a : Invocation}
    (e : LoadedEntry load a)
    (zero : offsetWord (bytes a.initial.mem) (buffers load.actualEntry a) = 0) :
    let p := buffers load.actualEntry a
    ∃ t, (registered os).run load a (zeroTrace p) t ∧ (registered os).returned load a t ∧
      t.regs.rax = 0 ∧ t.mem = a.initial.mem ∧
      ∀ event ∈ zeroTrace p, permitted p image.length 8 event := by
  dsimp only
  let p := buffers load.actualEntry a
  let s := a.initial
  let u := retire p.entry s 0
  let v := retire p.entry u 3
  let w := retire p.entry v 6
  let x := retire p.entry w 205
  let t := retire p.entry x 207
  have l := entry_live (os := os) e
  obtain ⟨_, _, _, _, link, _, _, _⟩ := e.linked
  have canonRet : canonical p.continuation = true := by
    change canonical (buffers load.actualEntry a).continuation = true
    rw [link]
    exact e.canonicalReturn
  have readZero : s.mem.readSize .q s.regs.rsi = 0 := by
    apply BitVec.eq_of_toNat_eq
    exact (le64 s.mem p.offset (e.leases.valid p.offsetRegion (by simp [p]))).symm.trans zero
  have rdx : u.regs.rdx = 0 := readZero
  have flag : v.flags.zf = true := by
    change (logic u .q u.regs.rdx).flags.zf = true
    rw [flag_zero, rdx]
    decide
  have pcS : s.rip = addr p.entry 0 := by simpa [s, p, addr] using e.pc
  have pcW : w.rip = addr p.entry 205 := by simp [w, retire, atPC, flag]
  have fu := (retire_frame p.entry s (off := 0) (by decide))
  have fv := (retire_frame p.entry u (off := 3) (by decide))
  have fw := (retire_frame p.entry v (off := 6) (by decide))
  have fx := (retire_frame p.entry w (off := 205) (by decide))
  have ft := (retire_frame p.entry x (off := 207) (by decide)).1
  have lu := live_same l fu.1 (fu.2 (by decide)) rfl
  have lv := live_same lu fv.1 (fv.2 (by decide)) rfl
  have sameW : w.mem = v.mem := by simp [w, retire, flag, atPC]
  have lw := live_same lv fw.1 (fw.2 (by decide)) sameW
  have lx := live_same lw fx.1 (fx.2 (by decide)) rfl
  have trace := steps_append (one_retire (off := 0) (by decide) l pcS e.canonicalCode canonRet) <|
    steps_append (one_retire (off := 3) (by decide) lu rfl e.canonicalCode canonRet) <|
    steps_append (one_retire (off := 6) (by decide) lv rfl e.canonicalCode canonRet) <|
    steps_append (one_retire (off := 205) (by decide) lw pcW e.canonicalCode canonRet)
      (one_retire (off := 207) (by decide) lx rfl e.canonicalCode canonRet)
  have pcRet : t.rip = returnPC load := by
    change x.mem.readSize .q x.regs.rsp = _
    rw [lx.rsp, lx.returnWord]
    exact link
  have f := fu.1.trans (fv.1.trans (fw.1.trans (fx.1.trans ft)))
  have fixed : (registered os).returned load a t := by
    refine ⟨pcRet, ?_, f.running.trans e.live, f.regs, f.ambient⟩
    change x.regs.rsp+8 = s.regs.rsp+8
    exact congrArg (·+8) lx.rsp
  have exactTrace : Steps p.entry (zeroTrace p) s t := by
    simpa only [observe, zeroTrace, plain, lx.rsp, List.singleton_append] using trace
  refine ⟨t, ⟨exactTrace, pcRet⟩, fixed, ?_, ?_, ?_⟩
  · rfl
  · exact sameW
  · intro event hit
    simp only [zeroTrace, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl
    · exact offset_event e.leases
    · exact plain_event e.leases (off := 3) (by decide)
    · exact plain_event e.leases (off := 6) (by decide)
    · exact plain_event e.leases (off := 205) (by decide)
    · exact stack_event e.leases

end Quic.HeapFree.X86_64
