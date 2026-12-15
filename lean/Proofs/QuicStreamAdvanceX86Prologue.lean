import Proofs.QuicStreamAdvanceX86Geometry

namespace Quic.StreamAdvance.X86_64

open X86 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

def workingStack (p : Buffers) : Address := frame p + 8

structure Saved (p : Buffers) (stream : Nat) (m : Mem) : Prop where
  state : m.readSize .q (workingStack p) = p.state
  stream : m.readSize .q (workingStack p + 8) = p.state + BitVec.ofNat 64 stream
  returning : m.readSize .q p.sp = p.ret

theorem code_size (os : OS) (p : Buffers) : (p.code os.profile).size = 202 := by
  cases os <;> rfl

theorem callee_size (os : OS) (p : Buffers) : (p.callee os.profile).size = 208 := by
  cases os <;> rfl

theorem stack_outside_wrapper {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (i : Nat) (fit : i < x86Image.length) :
    ¬ (p.stackRead os.profile).Contains (addr p.entry i) := by
  intro within
  apply geo.stackApart (p.code os.profile) (by simp) _ within
  exact address_inside p.entry geo.codeValid (by change i < (p.code os.profile).size; rwa [code_size])

theorem canonical_code {os : OS} {l : Load os.profile} {a : Invocation os} (entry : Loaded l a) :
    ∀ off ∈ x86Sites, canonical (addr (buffers a).entry off) = true := by
  intro off site
  exact (entry.codeExecutable _ (.inl (address_inside _ entry.geometry.codeValid (by
    change off < ((buffers a).code os.profile).size
    rw [code_size]
    have h := width_fits off site
    have positive : ∀ i ∈ x86Sites, 0 < width i := by decide +kernel
    have _ := positive off site
    change off + width off ≤ 202 at h
    omega)))).2

theorem canonical_release {os : OS} {l : Load os.profile} {a : Invocation os} (entry : Loaded l a) :
    canonical ((buffers a).entry + 168 - 48680) = true := by
  have target := (actual_release entry).2.1
  have base : (buffers a).entry = l.actualEntry := by simp [buffers, entry.caller]
  rw [base, ← target]
  simpa [buffers] using (entry.codeExecutable _ (.inr (address_inside _ entry.geometry.heapCodeValid (off := 0)
    (by change 0 < ((buffers a).callee os.profile).size; rw [callee_size]; decide)))).2

def prologue (base : Address) (s : Cpu) : Cpu :=
  scalar base (scalar base (scalar base (scalar base (scalar base s 0) 4) 7) 10) 14

def prologueTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 0, 4, []⟩, ⟨addr p.entry 4, 3, [(.read, p.offset, 8)]⟩,
    ⟨addr p.entry 7, 3, []⟩, ⟨addr p.entry 10, 4, [(.write, workingStack p, 8)]⟩,
    ⟨addr p.entry 14, 5, [(.write, workingStack p + 8, 8)]⟩]

set_option maxHeartbeats 2200000 in
theorem prologue_run {os : OS} {l : Load os.profile} {a : Invocation os}
    (entry : Loaded l a) :
    let p := buffers a
    let s := a.initial
    let t := prologue p.entry s
    Steps p.entry p.heapEntry (prologueTrace p) s t ∧
    t.rip = addr p.entry 19 ∧ t.regs.rsp = workingStack p ∧ t.ms = none ∧
    (∀ j, preserved j → t.regs.get j = s.regs.get j) ∧ ambient t = ambient s ∧
    MemoryFrame (p.stackWrite os.profile).Contains s.mem t.mem ∧
    Saved p (offsetWord (bytes s.mem) p) t.mem := by
  let p := buffers a
  let s := a.initial
  let b := p.entry
  let s0 := scalar b s 0
  let s4 := scalar b s0 4
  let s7 := scalar b s4 7
  let s10 := scalar b s7 10
  let s14 := scalar b s10 14
  have geo : Geometry os.profile p := entry.geometry
  have image : readsImage s.mem.read b x86Image := by simpa [b, p, buffers, entry.caller] using entry.wrapperImage
  have pc : s.rip = addr b 0 := by simpa [addr, Quic.HeapFree.X86_64.addr, b, p, buffers, entry.caller] using entry.pc
  have sp : s.regs.rsp - 40 = workingStack p := by
    unfold workingStack frame
    change s.regs.rsp - 40 = s.regs.rsp - 48 + 8
    bv_omega
  have word := (Quic.HeapFree.X86_64.le64 s.mem p.offset geo.offsetValid).symm
  change (s.mem.readSize .q p.offset).toNat = offsetWord (bytes s.mem) p at word
  have offset : s.mem.readSize .q p.offset = BitVec.ofNat 64 (offsetWord (bytes s.mem) p) :=
    BitVec.eq_of_toNat_eq (by rw [← word]; simp)
  let value := p.state + BitVec.ofNat 64 (offsetWord (bytes s.mem) p)
  let m := s.mem.writeSize .q (workingStack p) p.state
  have first : s10.mem = m := by change s.mem.writeSize .q (s.regs.rsp - 40) p.state = m; rw [sp]
  have second : s14.mem = m.writeSize .q (workingStack p + 8) value := by
    change s10.mem.writeSize .q (s.regs.rsp - 40 + 8) (s.mem.readSize .q p.offset + p.state) = _
    rw [first, sp, offset, BitVec.add_comm (BitVec.ofNat 64 _)]
  have frame10 : MemoryFrame (p.stackWrite os.profile).Contains s.mem s10.mem := by
    rw [first]
    exact stack_store geo _ 8 (by decide) _
  have add8 : workingStack p + 8 = frame p + BitVec.ofNat 64 16 := by unfold workingStack; bv_omega
  have spFrame : p.sp = frame p + BitVec.ofNat 64 48 := by unfold frame; bv_omega
  have frame14 : MemoryFrame (p.stackWrite os.profile).Contains s.mem s14.mem := by
    rw [second, add8]
    exact frame10.trans (first.symm ▸ stack_store geo m 16 (by decide) value)
  have saved : Saved p (offsetWord (bytes s.mem) p) s14.mem := by
    rw [second]
    constructor
    · change (m.writeSize .q (workingStack p + 8) value).readSize .q (workingStack p) = _
      rw [add8]
      exact (stack_keep geo m 8 16 (by decide) (by decide) (by decide) value).trans
        (stack_written geo s.mem 8 (by decide) p.state)
    · change (m.writeSize .q (workingStack p + 8) value).readSize .q (workingStack p + 8) = value
      rw [add8]
      exact stack_written geo m 16 (by decide) _
    · change (m.writeSize .q (workingStack p + 8) value).readSize .q p.sp =
        s.mem.readSize .q p.sp
      rw [add8, spFrame]
      exact (stack_keep geo m 48 16 (by decide) (by decide) (by decide) value).trans
        (stack_keep geo s.mem 48 8 (by decide) (by decide) (by decide) p.state)
  have code := canonical_code entry
  have reached : Steps b p.heapEntry (prologueTrace p) s s14 := by
    have i10 := frame10.image image (fun i hi eq => stack_outside_wrapper geo i hi (write_is_readable_stack os p _ eq))
    have executed :=
      scalarStep (callee := p.heapEntry) 0 (by decide) image pc entry.live code (fun h => by contradiction)
        (fun h => by contradiction)
        (scalarStep (s := s0) 4 (by decide) image rfl entry.live code (fun h => by contradiction)
          (fun h => by contradiction)
          (scalarStep (s := s4) 7 (by decide) image rfl entry.live code (fun h => by contradiction)
            (fun h => by contradiction)
            (scalarStep (s := s7) 10 (by decide) image rfl entry.live code (fun h => by contradiction)
              (fun h => by contradiction)
              (scalarStep (s := s10) 14 (by decide) i10 rfl entry.live code (fun h => by contradiction)
                (fun h => by contradiction) (.stop s14)))))
    change Steps b p.heapEntry _ s s14 at executed
    simpa only [observe, prologueTrace, show s7.regs.rsp = workingStack p from sp,
      show s10.regs.rsp = workingStack p from sp] using executed
  refine ⟨reached, rfl, sp, entry.live, ?_, rfl, frame14, saved⟩
  intro j h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Quic.StreamAdvance.X86_64
