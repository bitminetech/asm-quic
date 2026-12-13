import Proofs.QuicDerSigGetRISCV64Borrow
import Proofs.QuicDerSigGetRISCV64Resolved

set_option maxRecDepth 1000000
set_option maxHeartbeats 5000000

noncomputable section
namespace Quic.DerSigGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntGet (Access address address_add region slice callReturn)
open Quic.DerIntGet.RISCV64 (reg traceRV Resolved GPR)
open Quic.Put24.Contract (Load)

theorem callActive {g : Invocation} {s : RAMMachine} (active : Active g s) (dest link : Address) :
    Active g (callState s dest link) :=
  ((active.update .nextPC dest (by simp [ScratchRegister])).update .x1 link (by simp)).update
    .PC dest (by simp [ScratchRegister])

theorem callPrepared {p : Public} {g : Invocation} {s : RAMMachine} {start slot : Nat}
    (prep : Prepared p g s start slot) (target ret : Address) :
    Prepared p g (callState s target ret) start slot := by
  refine ⟨?_, ?_, ?_, ?_, ?_, prep.count, prep.offset, prep.nextCapacity, prep.magnitudeCapacity⟩
  all_goals
    rw [callState, read_put_other _ .PC _ _ (by decide), read_put_other _ .x1 _ _ (by decide),
      read_put_other _ .nextPC _ _ (by decide)]
    first | exact prep.input | exact prep.stack | exact prep.bounds | exact prep.next | exact prep.magnitude

theorem callResolved {s : RAMMachine} {f : Quic.DerIntGet.RISCV64.Assignment}
    (resolved : Resolved s f) (target ret : Address) : Resolved (callState s target ret) f :=
  (((resolved.stage target).pc .x1 ret (by intro r; cases r <;> decide)).pc .PC target
    (by intro r; cases r <;> decide))

theorem presenceOfResolved {s : RAMMachine} {f : Quic.DerIntGet.RISCV64.Assignment}
    (resolved : Resolved s f) : ∀ r ∈ [.x5, .x6, .x7, .x14, .x15, .x16], (s.regs.get? r).isSome := by
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show s.regs.get? .x5 = some (f .x5) from resolved .x5]; rfl
  · rw [show s.regs.get? .x6 = some (f .x6) from resolved .x6]; rfl
  · rw [show s.regs.get? .x7 = some (f .x7) from resolved .x7]; rfl
  · rw [show s.regs.get? .x14 = some (f .x14) from resolved .x14]; rfl
  · rw [show s.regs.get? .x15 = some (f .x15) from resolved .x15]; rfl
  · rw [show s.regs.get? .x16 = some (f .x16) from resolved .x16]; rfl

def IntegerValue (p : Quic.DerIntGet.Public) (g : Invocation) (m : RAMMachine) : Prop :=
  match (Quic.DerIntGet.result p).2 with
  | none => True
  | some v => liveWord g m p.next = BitVec.ofNat 64 v.next ∧
    match v.magnitude with
    | none => True
    | some bytes => slice (liveByte g m) p.magnitude 32 = bytes ∧
      Quic.DerIntGet.CanonicalPrefix ((p.bytes.take p.count).drop p.start) bytes (v.next-p.start)

theorem mappedInteger {l : Load .linuxRV} {g : Invocation} (h : Loaded l g) (reg : RegisteredInteger)
    {s : RAMMachine} {start slot : Nat} {f : Quic.DerIntGet.RISCV64.Assignment}
    (which : slot = 0 ∨ slot = 32) (enough : 64 ≤ (key l g).signatureCapacity)
    (active : Active g s) (prep : Prepared (key l g) g s start slot)
    (resolved : Resolved s f)
    (pc : s.regs.get? .PC = some (address l.actualEntry (if slot = 0 then 124 else 160))) :
    let p := key l g
    let site := if slot = 0 then 124 else 160
    let ret := address p.entry (site + 4)
    let q := integerPublic p ret start slot
    ∃ u t f', Executes [⟨address p.entry site, none, none⟩] s u ∧
      IntegerRun l g site (traceRV q) u t ∧ Executes (traceRV q) u t ∧
      t.regs.get? .PC = some ret ∧ t.regs.get? .x2 = some (frameAddress p) ∧
      t.regs.get? .x1 = some ret ∧ Active g t ∧ Resolved t f' ∧
      IntegerValue q g t ∧
      (∀ a, ¬ Quic.DerIntGet.Published q a → liveByte g t a = liveByte g s a) := by
  let p := key l g
  let site := if slot = 0 then 124 else 160
  have siteOK : site = 124 ∨ site = 160 := by rcases which with rfl | rfl <;> decide
  have measure : site < imageRISCV64.length := by rcases siteOK with atFirst | atSecond <;> rw [show site = _ from ‹_›] <;> decide
  have siteMem : site ∈ integerSites .linuxRV := by rcases siteOK with atFirst | atSecond <;> rw [show site = _ from ‹_›] <;> decide
  obtain ⟨inner, linked⟩ := nestedLoad h.linked siteMem measure
    (h.geometry.valid (region p.entry imageRISCV64.length) (by simp [p]))
  let u := callState s inner.actualEntry (callReturn inner)
  have runCall := callStep h linked active.frame siteOK pc
  have now := callActive active inner.actualEntry (callReturn inner)
  have prepAtCall := callPrepared prep inner.actualEntry (callReturn inner)
  have present := presenceOfResolved (callResolved resolved inner.actualEntry (callReturn inner))
  have callPC : u.regs.get? .PC = some inner.actualEntry := read_put _ _ _
  have callLink : u.regs.get? .x1 = some (callReturn inner) :=
    (read_put_other _ .PC .x1 _ (by decide)).trans (read_put _ _ _)
  have leaf := loadPreparedInteger h reg linked which enough now prepAtCall callPC callLink present
  obtain ⟨finish, witness⟩ := Quic.DerIntGet.RISCV64.witness leaf
  obtain ⟨assignment, exitResolved⟩ := Quic.DerIntGet.RISCV64.witnessResolved leaf witness
  let t := finish.machine
  let q := integerPublic p (address p.entry (site+4)) start slot
  have back : callReturn inner = address p.entry (site+4) := by
    rw [callReturn, linked.2.2.2.2, address_add]
    rfl
  have keyEq : Quic.DerIntGet.RISCV64.key inner (calleeGuest l g u) = q := by
    calc
      _ = integerPublic p (callReturn inner) start slot := preparedKey h linked now.frame prepAtCall
      _ = q := by rw [back]
  have run : Quic.DerIntGet.RISCV64.registered.run inner (calleeGuest l g u) (traceRV q) finish := by
    rw [← keyEq]
    exact witness.run
  have frame := witness.frame.1
  have live : Active g t := ⟨extendedFrame now.frame frame now.x1 now.x2,
    by rw [← frame.1 .x1 (by simp [ScratchRegister])]; exact now.x1,
    by rw [← frame.1 .x2 (by simp [ScratchRegister])]; exact now.x2,
    now.aux.trans witness.frame.2.1⟩
  have mapped : IntegerRun l g site (traceRV q) u t := by
    refine ⟨inner, linked, leaf, ?_⟩
    have layout : finish = calleeGuest l g t := run.1
    rw [← layout]
    exact run
  have after := Quic.DerIntGet.RISCV64.verifiedOutput leaf witness.run witness
  have result : IntegerValue q g t ∧
      (∀ a, ¬ Quic.DerIntGet.Published q a → liveByte g t a = liveByte g s a) := by
    change Quic.DerIntGet.RISCV64.OutputAt
      (Quic.DerIntGet.RISCV64.key inner (calleeGuest l g u)) (calleeGuest l g u) finish at after
    unfold Quic.DerIntGet.RISCV64.OutputAt at after
    rw [keyEq] at after
    have layout : finish = calleeGuest l g t := run.1
    rw [layout] at after
    exact ⟨after.1, after.2.1⟩
  have afterSP := (frame.1 .x2 (by simp [ScratchRegister])).symm.trans prepAtCall.stack
  have afterLink := (frame.1 .x1 (by simp [ScratchRegister])).symm.trans callLink
  exact ⟨u, t, assignment, runCall, mapped, run.2.1, witness.run.2.2.1.trans (congrArg some back),
    afterSP, afterLink.trans (congrArg some back), live, exitResolved, result.1, result.2⟩

end Quic.DerSigGet.RISCV64
