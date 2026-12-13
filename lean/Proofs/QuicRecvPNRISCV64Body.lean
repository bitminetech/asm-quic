import Proofs.QuicRecvPNRISCV64BodyEffects

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

def raiseImage (g : Guest) (i : Nat) : ByteMemory :=
  wordStore (entryBytes g) (slotAddress g.layout.space.base.toNat i + 8) (machinePacket g).toNat

def actionImage (g : Guest) : Update → ByteMemory
  | .duplicate => entryBytes g
  | .raise i => raiseImage g i
  | .lower i => lowerImage g (entryBytes g) i (machinePacket g).toNat
  | .insert i => insertRunImage g i (entryBytes g)
  | .bridge i => bridgeImageRV g i

def seenAction : Update → Bool
  | .duplicate => true
  | _ => false

def actionEvents (l : Load .linuxRV) (g : Guest) (i off : Nat) : List Access :=
  if off = 172 then []
  else if off = 132 then aboveEvents l g i ++ if aboveAdjacent g i then [] else insertBodyEvents l g i
  else if off = 86 then belowEvents l g i
  else [event (addr l.actualEntry 150) 2] ++ insertBodyEvents l g i

def actionCalls (l : Load .linuxRV) (g : Guest) (i off : Nat) : List Call :=
  if off = 172 then []
  else if off = 132 then (if aboveAdjacent g i then [] else [insertCall l g i])
  else if off = 86 then belowCalls l g i
  else [insertCall l g i]

def ActionBound (g : Guest) : Update → Prop
  | .duplicate => True
  | .raise i | .lower i => i < (machineCount g).toNat
  | .insert i => i ≤ (machineCount g).toNat
  | .bridge i => i + 1 < (machineCount g).toNat

theorem finishAction {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {p : Nat × Nat} {s : RAMMachine} (ex : WalkExit l g p s) (legal : (machineCount g).toNat ≤ 12) :
    let u := actionAt g p.1 p.2
    ∃ t, Fragment l g s (actionEvents l g p.1 p.2) (actionCalls l g p.1 p.2) t ∧
      PublishHead l g (if seenAction u then 172 else 166) t ∧
      OutsideAgree g (bytesAt g t) (actionImage g u) ∧ ActionBound g u := by
  cases ex with
  | @exhausted i s head idx =>
    obtain ⟨a, prep, args⟩ := atEnd loaded head idx
    obtain ⟨t, ran, publish, bytes⟩ := performInsert loaded args legal (by omega)
    simpa [actionAt,actionEvents,actionCalls,seenAction,actionImage,ActionBound,idx] using
      (show ∃ t, Fragment l g s ([event (addr l.actualEntry 150) 2] ++ insertBodyEvents l g i) [insertCall l g i] t ∧
        PublishHead l g 166 t ∧ OutsideAgree g (bytesAt g t) (insertRunImage g i (entryBytes g)) ∧ i ≤ (machineCount g).toNat
        from ⟨t, prep.append ran, publish, bytes, by omega⟩)
  | @found i s head stays active =>
    rcases classificationOptions g i with above | seen | skip | below
    · rw [above] at head
      obtain ⟨a, prefixRun, route⟩ := aboveCell loaded head (by omega)
      by_cases joined : aboveAdjacent g i
      · rw [if_pos joined] at route
        simp only [above, actionAt, actionEvents, actionCalls, show (132 : Nat) ≠ 172 by decide, if_neg,
          if_pos rfl, if_pos joined, List.append_nil, seenAction, actionImage, ActionBound]
        exact ⟨a,prefixRun,route.1,(fun q valid outside => (route.2 q valid).trans ((visibleFrame head.scan.prepared.outside).store _ _ q valid outside)),active⟩
      · rw [if_neg joined] at route
        obtain ⟨t, ran, ready, bytes⟩ := performInsert loaded route legal (by omega)
        simp only [above, actionAt, actionEvents, actionCalls, show (132 : Nat) ≠ 172 by decide, if_neg,
          if_pos rfl, if_neg joined, seenAction, actionImage, ActionBound]
        exact ⟨t,prefixRun.append ran,ready,bytes,Nat.le_of_lt active⟩
    · rw [seen] at head
      simp only [seen, actionAt, actionEvents, actionCalls, if_pos rfl, seenAction, actionImage, ActionBound]
      exact ⟨s,.nil s,head.scan.prepared.publishHead,visibleFrame head.scan.prepared.outside,True.intro⟩
    · exact False.elim (stays skip)
    · rw [below] at head
      obtain ⟨t, ran, ready, bytes⟩ := performBelow loaded head active legal
      by_cases joins : i + 1 < (machineCount g).toNat ∧ bridgeAdjacent g i
      · simp only [below, actionAt, actionEvents, actionCalls, show (86 : Nat) ≠ 172 by decide,
          show (86 : Nat) ≠ 132 by decide, if_neg, if_pos rfl, if_pos joins, seenAction, actionImage, ActionBound]
        rw [belowImage, if_pos joins] at bytes
        exact ⟨t,ran,ready,bytes,joins.1⟩
      · simp only [below, actionAt, actionEvents, actionCalls, show (86 : Nat) ≠ 172 by decide,
          show (86 : Nat) ≠ 132 by decide, if_neg, if_pos rfl, if_neg joins, seenAction, actionImage, ActionBound]
        rw [belowImage, if_neg joins] at bytes
        exact ⟨t,ran,ready,bytes,active⟩

end Quic.RecvPN.RISCV64
