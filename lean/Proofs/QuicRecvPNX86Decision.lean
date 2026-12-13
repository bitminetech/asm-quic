import Proofs.QuicRecvPNX86Exit
import Proofs.QuicRecvPNReference

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem classifyRoutes (pn lo hi : Word) :
    classifyExit pn lo hi ∈ [116, 169, 185, 191, 235] := by
  unfold classifyExit
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  split <;> (try split) <;> (try split) <;> decide +revert

theorem selectRoutes (g : Guest) (i fuel : Nat) :
    i ≤ (select g i fuel).1 ∧ (select g i fuel).1 ≤ i+fuel ∧
      (if (select g i fuel).2 = 198 then (select g i fuel).1 = i+fuel
       else (select g i fuel).1 < i+fuel ∧ (select g i fuel).2 ∈ [116,185,191,235]) := by
  induction fuel generalizing i with
  | zero => simp [select]
  | succ fuel ih =>
    unfold select
    dsimp
    split
    · have tail := ih (i+1)
      constructor
      · omega
      constructor
      · omega
      · rw [show i+(fuel+1) = i+1+fuel by omega]
        exact tail.2.2
    · rename_i advance
      have route := classifyRoutes (machinePacket g) (lowerWord g i) (upperWord g i)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at route
      rcases route with h | h | h | h | h
      all_goals try contradiction
      all_goals simp [h, show i < i + (fuel+1) by omega]

def actionAt (g : Guest) (i off : Nat) : Update :=
  if off = 116 then
    if i+1 < (machineCount g).toNat ∧ upperWord g (i+1) + 1 = machinePacket g then .bridge i else .lower i
  else if off = 185 then .raise i
  else if off = 235 then .duplicate
  else .insert i

def bodyAction (g : Guest) : Update :=
  let j := select g 0 (machineCount g).toNat
  actionAt g j.1 j.2

def lowerOnlyEvents {os : OS} (l : Load os.profile) (g : Guest) (i : Nat) : List Access :=
  lowerEvents l.actualEntry (bodyStack g) (slot g i) ++
    if i+1 < (machineCount g).toNat then checkEvents l.actualEntry (slot g (i+1)) else []

def bridgeBodyEvents {os : OS} (l : Load os.profile) (g : Guest) (i : Nat) (s : Cpu) : List Access :=
  lowerEvents l.actualEntry (bodyStack g) (slot g i) ++ checkEvents l.actualEntry (slot g (i+1)) ++
    removeCallEvents l g i s

inductive BodyMemory (g : Guest) {os : OS} (l : Load os.profile) : Update → Cpu → Mem → List Access → List Call → Prop where
  | duplicate (s : Cpu) : BodyMemory g l .duplicate s s.mem [] []
  | lower (i : Nat) (s : Cpu) : BodyMemory g l (.lower i) s
      (s.mem.writeSize .q (slot g i) (machinePacket g)) (lowerOnlyEvents l g i) []
  | raise (i : Nat) (s : Cpu) : BodyMemory g l (.raise i) s
      (s.mem.writeSize .q (addr (slot g i) 8) (machinePacket g)) (raiseEvents l.actualEntry (slot g i)) []
  | insert (i : Nat) (s pre : Cpu) (orig : pre.mem = s.mem)
      (space : pre.regs.r12 = g.layout.space.base) (packet : pre.regs.r13 = machinePacket g)
      (cursor : pre.regs.rsi = BitVec.ofNat 64 i) (stack : pre.regs.rsp = bodyStack g)
      (site : pre.rip = addr l.actualEntry 203) :
      BodyMemory g l (.insert i) s (Quic.RangeInsert.X86_64.callMemory (insertLinked g l pre))
        (prepareInsertEvents l.actualEntry (bodyStack g) (i == (machineCount g).toNat) ++ insertCallEvents l g pre)
        (callsAt l (row ⟨62, by decide⟩) (insertArguments g pre) (insertLinked g l pre))
  | bridge (i : Nat) (s : Cpu) (stack : s.regs.rsp = bodyStack g)
      (site : (lowerBridgeCheck l g i s).rip = addr l.actualEntry 146) :
      BodyMemory g l (.bridge i) s (Quic.RangeRemove.X86_64.callMemory (removeLinked g l i s))
        (bridgeBodyEvents l g i s)
        (callsAt l (row ⟨45, by decide⟩) (bridgeArguments g i (lowerBridgeCheck l g i s)) (removeLinked g l i s))

def actionSeen : Update → Bool
  | .duplicate => true
  | _ => false

theorem executeLower {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} {s : Cpu} (head : ScanExit l g (i,116) s)
    (within : i < (machineCount g).toNat) (legal : (machineCount g).toNat ≤ 12) :
    ∃ es cs t, Fragment l s es cs t ∧ BodyReady g t ∧ t.rip = addr l.actualEntry 231 ∧
      BodyMemory g l (actionAt g i 116) s t.mem es cs ∧ es.length ≤ 161 ∧ cs.length ≤ 1 := by
  obtain ⟨_, guard, state, cont, guardLength, guardTrace⟩ := lowerNextGuard loaded head within legal
  by_cases hasNext : i+1 < (machineCount g).toNat
  · obtain ⟨_, check, next, pc, checkLength, checkTrace⟩ := checkBridge loaded head hasNext legal state
    by_cases adjacent : upperWord g (i+1) + 1 = machinePacket g
    · rw [if_pos adjacent] at pc
      obtain ⟨_, _, t, bridge, ready, endPC, bytes, call, _, _, _, bridgeLength, callsLength, bridgeTrace⟩ :=
        performBridge loaded head (by omega) next pc
      refine ⟨_, _, t, (guard.append check).append bridge, ready, endPC, ?_, ?_, by simp [callsLength]⟩
      · change BodyMemory g l (actionAt g i 116) s t.mem _ ([] ++ [] ++ _)
        rw [List.nil_append, List.nil_append, actionAt, if_pos rfl, if_pos ⟨hasNext, adjacent⟩, bytes, call, guardTrace, checkTrace, bridgeTrace]
        exact .bridge _ _ head.stack pc
      · simp only [List.length_append, guardLength, checkLength]; omega
    · rw [if_neg adjacent] at pc
      refine ⟨_, [], _, guard.append check, next, pc, ?_, by simp [guardLength, checkLength], by decide⟩
      simp only [actionAt, if_neg (show ¬ (i+1 < (machineCount g).toNat ∧
        upperWord g (i+1) + 1 = machinePacket g) from fun h => adjacent h.2)]
      simpa only [guardTrace, checkTrace, lowerOnlyEvents, if_pos hasNext] using
        BodyMemory.lower (g := g) (l := l) i s
  · rw [if_pos (Nat.le_of_not_gt hasNext)] at cont
    refine ⟨_, [], _, guard, state, cont, ?_, by simp [guardLength], by decide⟩
    simp only [actionAt, if_neg (show ¬ (i+1 < (machineCount g).toNat ∧
      upperWord g (i+1) + 1 = machinePacket g) from fun h => hasNext h.1)]
    simpa only [guardTrace, lowerOnlyEvents, if_neg hasNext, List.append_nil] using
      BodyMemory.lower (g := g) (l := l) i s

theorem executeRoute {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (legal : (machineCount g).toNat ≤ 12) {p : Nat × Nat}
    (routes : if p.2 = 198 then p.1 = (machineCount g).toNat
      else p.1 < (machineCount g).toNat ∧ p.2 ∈ [116,185,191,235])
    (scan : ScanExit l g p s) :
    ∃ es cs t, Fragment l s es cs t ∧ BodyReady g t ∧
      t.rip = addr l.actualEntry (if actionSeen (actionAt g p.1 p.2) then 235 else 231) ∧
      BodyMemory g l (actionAt g p.1 p.2) s t.mem es cs ∧ es.length ≤ 161 ∧ cs.length ≤ 1 := by
  have eq : p = (p.1, p.2) := rfl
  by_cases endOfList : p.2 = 198
  · rw [if_pos endOfList] at routes
    have scan' : ScanExit l g (p.1,198) s := (show p = (p.1,198) by rw [← endOfList]) ▸ scan
    obtain ⟨pre, a, prep, aPC, aReady, orig, index, space, packet, prepBound, prepTrace⟩ := insertEndPrepared loaded scan'
    obtain ⟨_, _, t, body, ready, pc, mem, call, _, _, _, _, _, bodyBound, callsBound, bodyTrace⟩ := performInsert loaded aReady aPC space packet
    rw [endOfList]
    refine ⟨_, _, t, prep.append body, ready, pc, ?_, by simp only [List.length_append]; omega, by simp [callsBound]⟩
    rw [mem, List.nil_append, call, prepTrace, bodyTrace]
    have endFlag : (p.1 == (machineCount g).toNat) = true := beq_iff_eq.mpr routes
    have idx : a.regs.rsi = BitVec.ofNat 64 p.1 := by rw [index, routes, BitVec.ofNat_toNat]; simp
    simpa only [endFlag] using BodyMemory.insert (g := g) (l := l) p.1 s a orig space packet idx aReady.stack aPC
  · rw [if_neg endOfList] at routes
    obtain ⟨inside, cases⟩ := routes
    simp only [List.mem_cons, List.not_mem_nil, or_false] at cases
    rcases cases with low | high | insert | dup
    · have scan' : ScanExit l g (p.1,116) s := (show p = (p.1,116) by rw [← low]) ▸ scan
      obtain ⟨es, cs, t, frag, ready, pc, mem, eventsBound, callsBound⟩ := executeLower loaded scan' inside legal
      refine ⟨es, cs, t, frag, ready, ?_, ?_, eventsBound, callsBound⟩
      · rw [low, actionAt, if_pos rfl]
        split <;> exact pc
      · rwa [low]
    · have scan' : ScanExit l g (p.1,185) s := (show p = (p.1,185) by rw [← high]) ▸ scan
      obtain ⟨es, t, frag, ready, pc, mem, eventsBound, eventsTrace⟩ := raiseEndpoint loaded scan' (by omega)
      rw [high]
      refine ⟨es, [], t, frag, ready, pc, ?_, by omega, by decide⟩
      rw [mem, eventsTrace]
      exact .raise _ _
    · have scan' : ScanExit l g (p.1,191) s := (show p = (p.1,191) by rw [← insert]) ▸ scan
      obtain ⟨_, a, prep, aPC, aReady, orig, index, space, packet, prepBound, prepTrace⟩ := insertIndexPrepared loaded scan'
      obtain ⟨_, _, t, body, ready, pc, mem, call, _, _, _, _, _, bodyBound, callsBound, bodyTrace⟩ := performInsert loaded aReady aPC space packet
      rw [insert]
      refine ⟨_, _, t, prep.append body, ready, pc, ?_, by simp only [List.length_append]; omega, by simp [callsBound]⟩
      rw [mem, List.nil_append, call, prepTrace, bodyTrace]
      have endFlag : (p.1 == (machineCount g).toNat) = false := beq_eq_false_iff_ne.mpr (by omega)
      simpa only [endFlag] using
        BodyMemory.insert (g := g) (l := l) p.1 s a orig space packet index aReady.stack aPC
    · have scan' : ScanExit l g (p.1,235) s := (show p = (p.1,235) by rw [← dup]) ▸ scan
      rw [dup]
      exact ⟨[], [], s, .done _, scan'.ready, scan'.pc, .duplicate _, by decide, by decide⟩

theorem executeAction {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (legal : (machineCount g).toNat ≤ 12)
    (scan : ScanExit l g (select g 0 (machineCount g).toNat) s) :
    ∃ es cs t, Fragment l s es cs t ∧ BodyReady g t ∧
      t.rip = addr l.actualEntry (if actionSeen (bodyAction g) then 235 else 231) ∧
      BodyMemory g l (bodyAction g) s t.mem es cs ∧ es.length ≤ 161 ∧ cs.length ≤ 1 :=
  executeRoute loaded legal (by simpa only [Nat.zero_add] using (selectRoutes g 0 (machineCount g).toNat).2.2) scan

end Quic.RecvPN.X86_64
