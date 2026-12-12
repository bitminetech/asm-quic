import Expected.QuicRangesAddX86_64

namespace Quic.RangesAdd.X86_64

open X86

theorem image_decodes :
    offsets.all (fun off => (decode (image.drop off)).isSome) = true := by
  decide +kernel

theorem fetch_at {base : Val} {s : Cpu} (loaded : HasImage base s.mem) (off : Nat)
    (pc : s.rip = address base off) (validOff : off ∈ offsets) :
    fetch base s = decode (image.drop off) := by
  have less : off < 298 := by
    have bound : offsets.all (· < 298) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp bound off validOff)
  have seen : (List.range image.length).map (fun i => UInt8.ofBitVec (s.mem.read (address base i))) = image := by
    apply List.ext_getElem
    · simp
    · intro n hn hi
      simp [List.getElem_range, loaded n hi]
  unfold fetch
  rw [seen, pc]
  simp [address, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]

theorem transition_deterministic {base cont : Val} {s t u : Cpu}
    {left right : Quic.CrxTouches.Registered.Obs}
    (first : transition base cont s left t) (second : transition base cont s right u) :
    left = right ∧ t = u := by
  obtain ⟨_, _, _, i, fetchI, obsI, runI⟩ := first
  obtain ⟨_, _, _, j, fetchJ, obsJ, runJ⟩ := second
  have eq := Option.some.inj (fetchI.symm.trans fetchJ)
  subst j
  exact ⟨obsI.trans obsJ.symm, runI.trans runJ.symm⟩

theorem return_instruction (s : Cpu) (live : s.ms = none)
    (targetCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, targetCanonical, Value.writeView]

theorem fetched_return {base cont : Val} {s : Cpu} {off : Nat}
    (isReturn : off = 285 ∨ off = 291 ∨ off = 297)
    (loaded : HasImage base s.mem) (pc : s.rip = address base off)
    (live : s.ms = none) (beforeReturn : s.rip ≠ cont)
    (saved : s.mem.readSize .q s.regs.rsp = cont)
    (targetCanonical : canonical cont = true) :
    ∃ t obs, transition base cont s obs t ∧
      obs.data = [⟨.read, s.regs.rsp, 8⟩] ∧ t.rip = cont ∧
      t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = s.mem ∧
      t.regs.rax = s.regs.rax ∧ (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  have whereReturn : off ∈ offsets := by
    rcases isReturn with h | h | h <;> rw [h] <;> decide +kernel
  have decoded : decode (image.drop off) = some ⟨.ret, 1⟩ := by
    rcases isReturn with h | h | h <;> rw [h] <;> decide +kernel
  have fetched := (fetch_at loaded off pc whereReturn).trans decoded
  have atOff : (s.rip - base).toNat = off := by
    have bound : off < 2^64 := by rcases isReturn with h | h | h <;> omega
    rw [pc, address, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound]
  let t := {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := cont}
  refine ⟨t, observe ⟨.ret, 1⟩ s, ?_, rfl, rfl, live, rfl, rfl, rfl, ?_⟩
  · refine ⟨beforeReturn, live, by rwa [atOff], ⟨.ret, 1⟩, fetched, rfl, ?_⟩
    rw [return_instruction s live (by rwa [saved]), saved]
  · intro r hr
    rcases hr with h | h | h | h | h | h <;> subst r <;> rfl

end Quic.RangesAdd.X86_64
