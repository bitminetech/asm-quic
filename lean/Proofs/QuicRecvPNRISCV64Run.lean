import Proofs.QuicRecvPNRISCV64Body
import Proofs.QuicRecvPNRISCV64Determinism

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxHeartbeats 500000

def legalCount (g : Guest) : Bool := decide ((machineCount g).toNat ≤ 12)

def overflowEvents (l : Load .linuxRV) (g : Guest) : List Access :=
  [event (addr l.actualEntry 46) 4] ++
    if 12 < (machineCount g).toNat then [] else [event (addr l.actualEntry 50) 2]

def receiverEvents (l : Load .linuxRV) (g : Guest) : List Access :=
  let chosen := scanChoice g 0 (machineCount g).toNat
  [event l.actualEntry 2] ++ spillEvents l g 13 ++ setupEvents l g ++ overflowEvents l g ++
    (if legalCount g then
      walkEvents l g 0 (machineCount g).toNat ++ actionEvents l g chosen.1 chosen.2 ++
        publishEvents l g (seenAction (bodyAction g))
     else []) ++ statusEvents l (legalCount g) ++ restoreEvents l g 13 ++
    [event (addr l.actualEntry 210) 2,event (addr l.actualEntry 212) 2]

def receiverCalls (l : Load .linuxRV) (g : Guest) : List Call :=
  let chosen := scanChoice g 0 (machineCount g).toNat
  if legalCount g then actionCalls l g chosen.1 chosen.2 else []

def receiverImage (g : Guest) : ByteMemory :=
  if legalCount g then wordStore (actionImage g (bodyAction g)) g.layout.seen.base.toNat
    (if seenAction (bodyAction g) then 1 else 0)
  else entryBytes g

structure FullRun (l : Load .linuxRV) (g : Guest) (t : RAMMachine) : Prop where
  execution : Executes l g g.machine (receiverEvents l g) (receiverCalls l g) t
  abi : t.regs.get? .PC = some (retPC l) ∧ ∀ r, ¬ Volatile r → t.regs.get? r = g.machine.regs.get? r
  isolated : CallFrame g t
  result : x10.has t (if legalCount g then 0 else 2)
  bytes : OutsideAgree g (bytesAt g t) (receiverImage g)
  validAction : legalCount g → ActionBound g (bodyAction g)

theorem bodyAndPublish {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {s : RAMMachine} (head : BodyPrepared l g 46 s) (cap : x5.has s 12) :
    let chosen := scanChoice g 0 (machineCount g).toNat
    ∃ t, Fragment l g s
      (overflowEvents l g ++ if legalCount g then walkEvents l g 0 (machineCount g).toNat ++
        actionEvents l g chosen.1 chosen.2 ++ publishEvents l g (seenAction (bodyAction g))
        else []) (receiverCalls l g) t ∧
      PublishHead l g (if legalCount g then 178 else 182) t ∧
      OutsideAgree g (bytesAt g t) (receiverImage g) ∧
      (legalCount g → ActionBound g (bodyAction g)) := by
  obtain ⟨a, test, setup⟩ := overflowGuard loaded head cap
  by_cases invalid : 12 < (machineCount g).toNat
  · rw [if_pos invalid] at setup
    have no : legalCount g = false := by simp [legalCount, show ¬ (machineCount g).toNat ≤ 12 by omega]
    refine ⟨a, ?_, ?_, ?_, ?_⟩
    · simpa only [overflowEvents, receiverCalls, no, Bool.false_eq_true, if_false, List.append_nil] using test
    · rw [no]
      exact setup.publishHead
    · simpa only [receiverImage,no,Bool.false_eq_true,if_false] using visibleFrame setup.outside
    · simp [no]
  · rw [if_neg invalid] at setup
    have legal : (machineCount g).toNat ≤ 12 := by omega
    have yes : legalCount g = true := by simp [legalCount,legal]
    obtain ⟨b, scan, route⟩ := walk loaded legal (fuel := (machineCount g).toNat) (by omega) setup
    obtain ⟨c, effect, ready, bytes, bound⟩ := finishAction loaded route legal
    change PublishHead l g (if seenAction (bodyAction g) then 172 else 166) c at ready
    obtain ⟨t, report, finish, final⟩ := publishSeen loaded (seenAction (bodyAction g)) ready
    refine ⟨t, ?_, ?_, ?_, fun _ => bound⟩
    · simp only [yes, if_true, receiverCalls]
      simpa only [List.append_nil, List.nil_append] using test.append ((scan.append effect).append report)
    · rw [yes]
      exact finish
    · simp only [receiverImage, yes, if_true]
      exact fun q valid outside => (final q valid).trans ((bytes.store _ _) q valid outside)

theorem runReceiver {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) : ∃ t, FullRun l g t := by
  obtain ⟨a, first, frame⟩ := startSpills loaded
  obtain ⟨b, spill, saved⟩ := saveThrough loaded 13 (by decide) frame
  obtain ⟨c, prepare, body, cap⟩ := prepareBody loaded saved
  obtain ⟨d, actions, publish, bytes, bounded⟩ := bodyAndPublish loaded body cap
  obtain ⟨e, status, restore, bytes1⟩ := exitStatus loaded (legalCount g) publish
  obtain ⟨f, reload, final, bytes2⟩ := restoreThrough loaded 13 (by decide) restore
  obtain ⟨t, returnRun, pc, preserved, stable, code, bytes3⟩ := restoredABI loaded final
  have exec := (((((((first.append spill).append prepare).append actions).append status).append reload).append returnRun).finish pc)
  have visible := bytes
  rw [← bytes1, ← bytes2, ← bytes3] at visible
  exact ⟨t, ⟨by simpa only [receiverEvents, List.append_assoc, List.nil_append, List.append_nil] using exec, ⟨pc,preserved⟩,stable,code,visible,bounded⟩⟩

theorem modelRun {l : Load .linuxRV} {g t : Guest} {es cs} (loaded : Loaded l g)
    (actual : model.run l g es cs t) :
    es = receiverEvents l g ∧ cs = receiverCalls l g ∧ t.layout = g.layout ∧ t.stack = g.stack ∧
      t.outside = g.outside ∧ FullRun l g t.machine := by
  obtain ⟨u, rfl, ran⟩ := actual
  obtain ⟨candidate, proof⟩ := runReceiver loaded
  obtain ⟨he,hc,hm⟩ := deterministic ran proof.execution
  exact ⟨he,hc,rfl,rfl,rfl,hm.symm ▸ proof⟩

end Quic.RecvPN.RISCV64
