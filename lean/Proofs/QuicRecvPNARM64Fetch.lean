import Expected.QuicRecvPNARM64

namespace Quic.RecvPN.ARM64

open Arm64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem fetchInstruction {base : Address} {code : Linked.Code} {s : State}
    (loaded : HasImage base code s.mem) (i : Fin (words code).length)
    (site : 4 * i.val ∈ code.starts) (bound : 4 * i.val < 2 ^ 64)
    (pc : s.pc = addr base (4 * i.val)) :
    fetchAt base code s = Arm64.decode (words code)[i] := by
  have delta : (s.pc - base).toNat = 4 * i.val := by
    rw [pc]
    unfold addr
    have arithmetic : base + BitVec.ofNat 64 (4 * i.val) - base =
        BitVec.ofNat 64 (4 * i.val) := by bv_omega
    simp [arithmetic, Nat.mod_eq_of_lt bound]
  obtain ⟨aligned, executable, word⟩ := loaded i
  unfold fetchAt
  rw [delta, if_pos (List.contains_iff_mem.mpr site), pc]
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word]
  rfl

theorem liveInsertInstruction {os : OS} {l : Load os.profile} {s : State}
    (loaded : HasImage (Linked.insertEntry l) (Linked.insertCode os.profile) s.mem)
    (i : Fin (words (Linked.insertCode os.profile)).length)
    (pc : s.pc = addr (Linked.insertEntry l) (4 * i.val)) :
    fetchAt (Linked.insertEntry l) (Linked.insertCode os.profile) s =
      Arm64.decode (words (Linked.insertCode os.profile))[i] := by
  apply fetchInstruction loaded i _ _ pc
  · have sites : (Linked.insertCode os.profile).starts = (List.range 32).map (4 * ·) := by
      cases os <;> rfl
    rw [sites]
    exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by cases os <;> exact i.isLt), rfl⟩
  · have hi : i.val < 32 := by cases os <;> exact i.isLt
    omega

theorem directNestedDecodes (os : OS) :
    Arm64.decode (words (Linked.recvCode os.profile))[({ val := 38, isLt := by cases os <;> decide } :
      Fin (words (Linked.recvCode os.profile)).length)] = some (.bl 264) ∧
    Arm64.decode (words (Linked.recvCode os.profile))[({ val := 55, isLt := by cases os <;> decide } :
      Fin (words (Linked.recvCode os.profile)).length)] = some (.bl 68) := by
  cases os <;> decide +kernel

end Quic.RecvPN.ARM64
