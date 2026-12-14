import Expected.QuicSetLossTimerRFCX86_64Prologue
import Proofs.QuicCloseTimerX86_64Prefix

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.SetLossTimer.X86_64 (observe)
open Quic.PTOPeriod (Event apart)
open Quic.CloseTimer.X86_64 (foldRead immediate_sub subApart)

set_option maxRecDepth 4096

private def spilled (s : Cpu) (n : Nat) : Mem :=
  ((prologueStores s).take n).foldl (fun m (a, v) => m.writeSize .q a v) s.mem

private theorem spillImage (base : Val) (s : Cpu) (n : Nat)
    (img : memoryImage base s.mem = image) (outside : apart base image.length (s.regs.rsp - 32) 32) :
    memoryImage base (spilled s n) = image := by
  rw [← img]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  refine foldRead ((prologueStores s).take n) base image.length s.mem ?_ i (List.mem_range.mp hi)
  intro p hp
  have slot (j : Nat) (hj : j + 8 ≤ 32) := subApart outside
    (i := 0) (j := j) (m := image.length) (n := 8) (by omega) hj
  have at8 : s.regs.rsp - 32 + BitVec.ofNat 64 24 = s.regs.rsp - 8 := by bv_omega
  have at16 : s.regs.rsp - 32 + BitVec.ofNat 64 16 = s.regs.rsp - 16 := by bv_omega
  have at24 : s.regs.rsp - 32 + BitVec.ofNat 64 8 = s.regs.rsp - 24 := by bv_omega
  have h := List.mem_of_mem_take hp
  simp [prologueStores] at h
  rcases h with rfl | rfl | rfl | rfl
  · simpa only [BitVec.add_zero, at8] using slot 24 (by decide)
  · simpa only [BitVec.add_zero, at16] using slot 16 (by decide)
  · simpa only [BitVec.add_zero, at24] using slot 8 (by decide)
  · simpa only [BitVec.add_zero] using slot 0 (by decide)

private theorem pushReg (s : Cpu) (g : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.push .q (.reg g), len⟩ s =
      {s with
        regs := {s.regs with rsp := s.regs.rsp - 8}
        mem := s.mem.writeSize .q (s.regs.rsp - 8) (s.regs.get g), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.push,
    Cpu.setReg, Cpu.setRip, Cpu.writeMem, Regs.get, Regs.set, Value.writeView]

theorem prologue_with_ambient :
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base → memoryImage base s.mem = image →
    apart base image.length (s.regs.rsp - 32) 32 →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = [(base, none, some (s.regs.rsp - 8, 8)), (base + 1, none, some (s.regs.rsp - 16, 8)),
        (base + 2, none, some (s.regs.rsp - 24, 8)), (base + 4, none, some (s.regs.rsp - 32, 8)),
        (base + 6, none, none)] ∧
      t.rip = base + 10 ∧ t.ms = none ∧ t.regs = {s.regs with rsp := s.regs.rsp - 56} ∧
      t.mem = (prologueStores s).foldl (fun m (a, v) => m.writeSize .q a v) s.mem ∧
      memoryImage base t.mem = image ∧ Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s := by
  intro base s live pc img outside
  let a : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp - 8}, mem := spilled s 1, rip := base + 1}
  let b : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp - 16}, mem := spilled s 2, rip := base + 2}
  let c : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp - 24}, mem := spilled s 3, rip := base + 4}
  let d : Cpu := {s with regs := {s.regs with rsp := s.regs.rsp - 32}, mem := spilled s 4, rip := base + 6}
  let t : Cpu := {d with
    regs := {s.regs with rsp := s.regs.rsp - 56}
    rip := base + 10
    flags := Flags.sub .q (s.regs.rsp - 32) 24 s.flags}
  have ra : s.regs.rsp - 8#64 - 8#64 = s.regs.rsp - 16#64 := by rw [BitVec.sub_sub]; rfl
  have rb : s.regs.rsp - 16#64 - 8#64 = s.regs.rsp - 24#64 := by rw [BitVec.sub_sub]; rfl
  have rc : s.regs.rsp - 24#64 - 8#64 = s.regs.rsp - 32#64 := by rw [BitVec.sub_sub]; rfl
  have h1 : step ⟨.push .q (.reg .rbx), 1⟩ s = a := by rw [pushReg _ _ _ live, pc]; rfl
  have h2 : step ⟨.push .q (.reg .rbp), 1⟩ a = b := by
    rw [pushReg a _ _ live]
    simp only [a, b, BitVec.sub_sub, BitVec.add_assoc]
    rfl
  have h3 : step ⟨.push .q (.reg .r12), 2⟩ b = c := by
    rw [pushReg b _ _ live]
    simp only [b, c, BitVec.sub_sub, BitVec.add_assoc]
    rfl
  have h4 : step ⟨.push .q (.reg .r13), 2⟩ c = d := by
    rw [pushReg c _ _ live]
    simp only [c, d, BitVec.sub_sub, BitVec.add_assoc]
    rfl
  have h5 : step ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩ d = t := by
    rw [immediate_sub d _ _ _ live]
    simp only [d, t, Regs.get, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView,
      Regs.set, BitVec.sub_sub, BitVec.add_assoc]
    rfl
  have fetchAt (u : Cpu) (k : Nat) (hi : k < 2^64) (loc : u.rip = base + BitVec.ofNat 64 k)
      (imageRead : memoryImage base u.mem = image) (i : Instr)
      (decodeAt : decode (image.drop k) = some i) : fetch base u = some i := by
    unfold fetch
    rw [imageRead, loc]
    have cancel : base + BitVec.ofNat 64 k - base = BitVec.ofNat 64 k := by bv_omega
    rwa [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
  have f1 := fetchAt s 0 (by decide) (by simpa using pc) img _ (by decide : decode (image.drop 0) = some ⟨.push .q (.reg .rbx), 1⟩)
  have f2 := fetchAt a 1 (by decide) rfl (spillImage base s 1 img outside) _ (by decide : decode (image.drop 1) = some ⟨.push .q (.reg .rbp), 1⟩)
  have f3 := fetchAt b 2 (by decide) rfl (spillImage base s 2 img outside) _ (by decide : decode (image.drop 2) = some ⟨.push .q (.reg .r12), 2⟩)
  have f4 := fetchAt c 4 (by decide) rfl (spillImage base s 3 img outside) _ (by decide : decode (image.drop 4) = some ⟨.push .q (.reg .r13), 2⟩)
  have f5 := fetchAt d 6 (by decide) rfl (spillImage base s 4 img outside) _ (by decide : decode (image.drop 6) = some ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩)
  have one (u v : Cpu) (i : Instr) (alive : u.ms = none) (fetches : fetch base u = some i)
      (exec : step i u = v) {ev : List Event} (rest : Fetched base v ev t) :
      Fetched base u (observe i u :: ev) t :=
    Fetched.next alive fetches (exec.symm ▸ rest)
  have full := one s a _ live f1 h1 <| one a b _ live f2 h2 <| one b c _ live f3 h3 <|
    one c d _ live f4 h4 <| one d t _ live f5 h5 (.done t)
  refine ⟨_, t, full, ?_, rfl, live, rfl, rfl, spillImage base s 4 img outside, rfl⟩
  simp [observe, Quic.PTOPeriod.X86_64.observe, a, b, c, d, pc, ra, rb, rc]

theorem prologue_equal : PrologueExpected := by
  intro base s live pc img outside
  obtain ⟨trace, t, run, obs, loc, alive, regs, mem, loaded, _⟩ := prologue_with_ambient base s live pc img outside
  exact ⟨trace, t, run, obs, loc, alive, regs, mem, loaded⟩

end Quic.SetLossTimer.RFC9002.X86_64
