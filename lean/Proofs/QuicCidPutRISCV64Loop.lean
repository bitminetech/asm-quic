import Proofs.QuicCidPutRISCV64Chunk

noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
namespace Quic.CidPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Copy (address Inside Copied)
open Quic.Put24.Contract (Load)

theorem outsideView {l : Load .linuxRV} {s : Input} (h : Entry l s)
    {now : RAMMachine} (stable : Stable s now) (a : Address) (outside : ¬ Inside s.dst 32 a) :
    view now s.physicalAt a = view s.state s.physicalAt a := by
  unfold view
  rw [← stable.2 _ (h.noAlias a outside)]

theorem transfersSucc (p : Contract.Public) (first count : Nat) :
    transfers p first (count + 1) = transfer p first ++ transfers p (first + 1) count := by
  simp [transfers, List.range_succ_eq_map, List.flatMap_map, Nat.add_assoc, Nat.add_comm 1]

theorem loop {l : Load .linuxRV} {s : Input} (h : Entry l s)
    (i n : Nat) (total : i + n = (key l s).count) {now : RAMMachine} (cursor : Cursor l s now i n)
    (copied : Copied (view (setupFinal l s) s.physicalAt) (view now s.physicalAt)
      (address s.dst 8) s.src i) :
    ∃ out : RAMMachine,
      Executes (key l s) (transfers (key l s) i n ++ suffix (key l s)) now out ∧
      out.regs.get? .x10 = some 0 ∧
      out.regs.get? .PC = some (Contract.continuation l) ∧
      out.regs.get? .nextPC = some (Contract.continuation l) ∧
      Stable s out ∧
      Copied (view (setupFinal l s) s.physicalAt) (view out s.physicalAt)
        (address s.dst 8) s.src (key l s).count := by
  have small : (key l s).count ≤ 20 := h.geometry.countBound
  have fit : s.dst.toNat + 32 ≤ 2^64 := h.geometry.dstValid
  have payload : (address s.dst 8).toNat = s.dst.toNat + 8 := Quic.Copy.address_toNat _ _ (by omega)
  have dstFit : (address s.dst 8).toNat + (key l s).count ≤ 2^64 := by omega
  have dstInside (a : Address) (half : Inside (address s.dst 8) (key l s).count a) :
      Inside s.dst 32 a := by
    unfold Inside at *
    omega
  have safe : Quic.Copy.ForwardSafe (address s.dst 8) s.src (key l s).count :=
    .inr fun a half => h.geometry.separatedSource a (dstInside a half)
  induction n generalizing i now with
  | zero =>
    have idx : i = (key l s).count := by omega
    subst i
    let a := setPCs now (address l.actualEntry 36)
    let b := setRegPC a (address l.actualEntry 38) .x10 0
    let out := setPCs b (Contract.continuation l)
    have aStable := stablePC cursor.stable (address l.actualEntry 36)
    have bStable := stableRegPC aStable (address l.actualEntry 38) .x10 0 (by decide)
    have fst : Executes (key l s) [event (key l s) 18] now a :=
      guard h cursor.stable 0 cursor.pc cursor.count
    have snd := success h aStable (read_put _ _ _)
    have last := resume h bStable (read_put _ _ _)
    have ran : Executes (key l s) (suffix (key l s)) now out :=
      followedBy fst (followedBy snd last)
    refine ⟨out, by simpa [transfers] using ran, ?_, read_put _ _ _,
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _), stablePC bStable _, copied⟩
    rw [show out = setPCs b (Contract.continuation l) from rfl, otherPC _ _ _ (by decide) (by decide)]
    exact changedReg _ _ _ _ (by decide)
  | succ n ih =>
    have hi : i < (key l s).count := by omega
    have nz : BitVec.ofNat 64 (n+1) ≠ 0 := by
      intro equal
      have u := congrArg BitVec.toNat equal
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n+1 < 2^64 by omega)] at u
    obtain ⟨next, first, nextCursor, effect⟩ := byteChunk h cursor hi nz
    have nextBytes : Copied (view (setupFinal l s) s.physicalAt) (view next s.physicalAt)
        (address s.dst 8) s.src (i+1) := by
      refine Quic.Copy.extend dstFit h.geometry.srcValid safe copied (by omega) ?_ ?_
      · intro j hj
        have eq : j = 0 := by omega
        subst j
        simp only [Nat.add_zero, addressOf, effect, byteViewAt]
        have within : Inside s.src (key l s).count (address s.src i) :=
          insideOf h.geometry.srcValid hi
        have outside : ¬ Inside s.dst 32 (address s.src i) :=
          fun hit => h.geometry.separatedSource _ hit within
        rw [outsideView h cursor.stable _ outside, h.sourceView i hi]
        rfl
      · intro a apart
        rw [effect]
        exact byteViewFrame h _ _ (by omega) _ _ (by simpa only [addressOf, Nat.add_zero] using apart 0 (by decide))
    obtain ⟨out, tail, specs⟩ := ih (i+1) (by omega) nextCursor nextBytes
    refine ⟨out, ?_, specs⟩
    rw [transfersSucc, List.append_assoc]
    exact followedBy first tail

theorem replay {l : Load .linuxRV} {s : Input} (h : Entry l s) :
    ∃ out : RAMMachine, Executes (key l s) (trace (key l s)) s.state out ∧
      out.regs.get? .x10 = some 0 ∧
      out.regs.get? .PC = some (Contract.continuation l) ∧
      out.regs.get? .nextPC = some (Contract.continuation l) ∧
      Stable s out ∧
      Copied (view (setupFinal l s) s.physicalAt) (view out s.physicalAt)
        (address s.dst 8) s.src (key l s).count := by
  have start := Quic.Copy.copied_zero (view (setupFinal l s) s.physicalAt) (address s.dst 8) s.src
  obtain ⟨out, rest, specs⟩ := loop h 0 _ (Nat.zero_add _) (initialCursor h) start
  refine ⟨out, ?_, specs⟩
  rw [trace, List.append_assoc]
  exact followedBy (setupRun h) rest

end Quic.CidPut.RISCV64
