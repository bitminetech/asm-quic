import Proofs.QuicRecvPNX86Calls

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

structure SamePublic {os : OS} (l l' : Load os.profile) (g g' : Guest) : Prop where
  entry : l.actualEntry = l'.actualEntry
  stack : g.machine.regs.rsp = g'.machine.regs.rsp
  space : g.layout.space.base = g'.layout.space.base
  packet : g.layout.packet.base = g'.layout.packet.base
  seen : g.layout.seen.base = g'.layout.seen.base
  count : machineCount g = machineCount g'
  pn : machinePacket g = machinePacket g'
  ranges : (machineCount g).toNat ≤ 12 → machineRanges g = machineRanges g'

theorem comparison {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (loaded : Loaded os l g) (loaded' : Loaded os l' g')
    (keyEq : key (model os) l g = key (model os) l' g') : SamePublic l l' g g' := by
  have metadata := congrArg Public.ack keyEq
  change view (model os) g = view (model os) g' at metadata
  have count := congrArg ACKMetadata.count metadata
  change readWord (entryBytes g) (g.layout.space.base.toNat+72) =
    readWord (entryBytes g') (g'.layout.space.base.toNat+72) at count
  rw [actionCount loaded, actionCount loaded'] at count
  have pn := congrArg ACKMetadata.pn metadata
  change readWord (entryBytes g) g.layout.packet.base.toNat = readWord (entryBytes g') g'.layout.packet.base.toNat at pn
  rw [actionPacket g, actionPacket g'] at pn
  refine ⟨congrArg Public.entry keyEq, congrArg Public.stack keyEq, congrArg Public.space keyEq,
    congrArg Public.packet keyEq, congrArg Public.seen keyEq, BitVec.eq_of_toNat_eq count,
    BitVec.eq_of_toNat_eq pn, ?_⟩
  intro legal
  have ranges := congrArg ACKMetadata.ranges metadata
  change
    (if readWord (entryBytes g) (g.layout.space.base.toNat+72) ≤ capacity then
      decode (entryBytes g) g.layout.space.base.toNat (readWord (entryBytes g) (g.layout.space.base.toNat+72)) else []) =
    (if readWord (entryBytes g') (g'.layout.space.base.toNat+72) ≤ capacity then
      decode (entryBytes g') g'.layout.space.base.toNat (readWord (entryBytes g') (g'.layout.space.base.toNat+72)) else []) at ranges
  rw [actionCount loaded, actionCount loaded', if_pos (show _ ≤ capacity from legal),
    if_pos (show _ ≤ capacity from count ▸ legal)] at ranges
  exact ranges

theorem SamePublic.frame {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (same : SamePublic l l' g g') : frame g.machine = frame g'.machine := by
  unfold X86_64.frame
  rw [same.stack]

theorem SamePublic.bodyStack {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (same : SamePublic l l' g g') : bodyStack g = bodyStack g' := by
  unfold X86_64.bodyStack
  rw [same.frame]

theorem SamePublic.slot {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (same : SamePublic l l' g g') (i : Nat) : slot g i = slot g' i := by
  unfold X86_64.slot
  rw [same.space]

theorem publicRangeWords {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (same : SamePublic l l' g g') (legal : (machineCount g).toNat ≤ 12) {i : Nat}
    (active : i < (machineCount g).toNat) : lowerWord g i = lowerWord g' i ∧ upperWord g i = upperWord g' i := by
  have i₁ : i < (machineRanges g).length := (rangesLength g).symm ▸ active
  have i₂ : i < (machineRanges g').length := by rw [rangesLength, ← same.count]; exact active
  have words := rangeWordsAt g i₁
  have words' := rangeWordsAt g' i₂
  have rg := same.ranges legal
  have atIndex : (machineRanges g)[i] = (machineRanges g')[i] :=
    Option.some.inj (by
      have h := congrArg (fun r : List Range => r[i]?) rg
      simpa only [List.getElem?_eq_getElem i₁, List.getElem?_eq_getElem i₂] using h)
  exact ⟨BitVec.eq_of_toNat_eq (words.1.symm.trans ((congrArg Range.lo atIndex).trans words'.1)),
    BitVec.eq_of_toNat_eq (words.2.symm.trans ((congrArg Range.hi atIndex).trans words'.2))⟩

theorem publicScan {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (same : SamePublic l l' g g') (legal : (machineCount g).toNat ≤ 12)
    (i fuel : Nat) (bound : i + fuel ≤ (machineCount g).toNat) :
    scanEvents l.actualEntry g i fuel = scanEvents l'.actualEntry g' i fuel := by
  induction fuel generalizing i with
  | zero => simp only [scanEvents, same.entry, same.bodyStack]
  | succ n ih =>
    obtain ⟨lo, hi⟩ := publicRangeWords same legal (i := i) (by omega)
    simp only [scanEvents]
    rw [ih (i+1) (by omega)]
    simp only [same.entry, same.bodyStack, same.slot, same.pn, lo, hi]

private theorem pushPublic {s s' : Cpu} (stack : s.regs.rsp = s'.regs.rsp) (base : Address) (n : Nat) :
    pushEvents base s n = pushEvents base s' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pushEvents, ih, spill, stack]

private theorem popPublic {s s' : Cpu} (stack : s.regs.rsp = s'.regs.rsp) (base : Address) (n : Nat) :
    popEvents base s n = popEvents base s' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [popEvents, ih, spill, stack]

theorem publicCountEvents {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (same : SamePublic l l' g g') : countEvents l.actualEntry g = countEvents l'.actualEntry g' := by
  simp only [countEvents, entryEvents, same.entry, pushPublic same.stack, same.frame, same.packet, same.space]

theorem publicStartEvents {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (same : SamePublic l l' g g') : startEvents l.actualEntry g = startEvents l'.actualEntry g' := by
  unfold startEvents
  rw [publicCountEvents same, same.entry, same.bodyStack]

theorem publicExitEvents {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (same : SamePublic l l' g g') : exitEvents l.actualEntry g.machine = exitEvents l'.actualEntry g'.machine := by
  simp only [exitEvents, same.entry, same.stack, popPublic same.stack]

theorem publicAction {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (loaded : Loaded os l g) (loaded' : Loaded os l' g') (same : SamePublic l l' g g')
    (legal : (machineCount g).toNat ≤ 12) : bodyAction g = bodyAction g' := by
  rw [agrees loaded legal, agrees loaded' (same.count ▸ legal), same.pn, same.ranges legal]

namespace Insert
open Quic.RangeInsert.X86_64

theorem publicCallTrace (base : Address) (s t : Cpu) (space : s.regs.rdi = t.regs.rdi)
    (stack : s.regs.rsp = t.regs.rsp) (idxPtr : s.regs.rsi = t.regs.rsi)
    (packetPtr : s.regs.rdx = t.regs.rdx) (cnt : count s = count t) (idx : index s = index t) :
    callTrace base s = callTrace base t := by
  simp only [callTrace, entryTrace, preloadTrace, insertionCursor, cnt, idx, space, stack, idxPtr, packetPtr]

end Insert

namespace Remove
open Quic.RangeRemove.X86_64

theorem publicCallTrace (base : Address) (s t : Cpu) (space : s.regs.rdi = t.regs.rdi)
    (stack : s.regs.rsp = t.regs.rsp) (idxPtr : s.regs.rsi = t.regs.rsi)
    (cnt : count s = count t) (idx : index s = index t) :
    callTrace base s = callTrace base t := by
  simp only [callTrace, entryTrace, preloadTrace, cnt, idx, space, stack, idxPtr]

end Remove

private theorem publicInsertEvents {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (loaded : Loaded os l g) (loaded' : Loaded os l' g') (same : SamePublic l l' g g')
    {s s' : Cpu} {i : Nat} (fr : FrameOnly g.machine s.mem) (fr' : FrameOnly g'.machine s'.mem)
    (sp : s.regs.rsp = bodyStack g) (sp' : s'.regs.rsp = bodyStack g')
    (space : s.regs.r12 = g.layout.space.base) (space' : s'.regs.r12 = g'.layout.space.base)
    (idx : s.regs.rsi = BitVec.ofNat 64 i) (idx' : s'.regs.rsi = BitVec.ofNat 64 i) :
    insertCallEvents l g s = insertCallEvents l' g' s' := by
  let a := insertLinked g l s
  let b := insertLinked g' l' s'
  have count : Quic.RangeInsert.X86_64.count a = machineCount g := by
    change a.mem.readSize .q (s.regs.r12 + 72) = _
    rw [space]
    exact countOfFrame loaded (insertFrame loaded fr sp)
  have count' : Quic.RangeInsert.X86_64.count b = machineCount g' := by
    change b.mem.readSize .q (s'.regs.r12 + 72) = _
    rw [space']
    exact countOfFrame loaded' (insertFrame loaded' fr' sp')
  have stack : a.regs.rsp = b.regs.rsp := by
    change s.regs.rsp - 8 = s'.regs.rsp - 8
    rw [sp, sp', same.bodyStack]
  have base : a.regs.rdi = b.regs.rdi := space.trans (same.space.trans space'.symm)
  have idxPtr : a.regs.rsi = b.regs.rsi := congrArg (fun f => addr f 24) same.frame
  have pnPtr : a.regs.rdx = b.regs.rdx := congrArg (fun f => addr f 32) same.frame
  have index := (insertWords loaded (l := l) sp).1
  have index' := (insertWords loaded' (l := l') sp').1
  have indexEq : Quic.RangeInsert.X86_64.index a = Quic.RangeInsert.X86_64.index b :=
    index.trans (idx.trans (idx'.symm.trans index'.symm))
  have entry : Linked.insertEntry l = Linked.insertEntry l' := by
    rw [insertBinding loaded, insertBinding loaded', same.entry]
  have trace := Insert.publicCallTrace (Linked.insertEntry l') a b base stack idxPtr pnPtr
    (count.trans (same.count.trans count'.symm)) indexEq
  unfold insertCallEvents
  rw [same.entry, same.bodyStack, same.frame, entry, trace]

private theorem publicRemoveEvents {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (loaded : Loaded os l g) (loaded' : Loaded os l' g') (same : SamePublic l l' g g')
    {s s' : Cpu} {i : Nat} (fr : FrameOnly g.machine s.mem) (fr' : FrameOnly g'.machine s'.mem)
    (sp : s.regs.rsp = bodyStack g) (sp' : s'.regs.rsp = bodyStack g') (valid : i < 12) :
    removeCallEvents l g i s = removeCallEvents l' g' i s' := by
  let a := removeLinked g l i s
  let b := removeLinked g' l' i s'
  have stack : a.regs.rsp = b.regs.rsp := by
    change s.regs.rsp - 8 = s'.regs.rsp - 8
    rw [sp, sp', same.bodyStack]
  have base : a.regs.rdi = b.regs.rdi := same.space
  have ptr : a.regs.rsi = b.regs.rsi := congrArg (fun f => addr f 32) same.frame
  obtain ⟨count, index⟩ := bridgeWords loaded (l := l) (i := i) sp valid fr
  obtain ⟨count', index'⟩ := bridgeWords loaded' (l := l') (i := i) sp' valid fr'
  have entry : Linked.removeEntry l = Linked.removeEntry l' := by
    rw [removeBinding loaded, removeBinding loaded', same.entry]
  have trace := Remove.publicCallTrace (Linked.removeEntry l') a b base stack ptr
    (count.trans (same.count.trans count'.symm)) (index.trans index'.symm)
  unfold removeCallEvents
  rw [same.entry, same.bodyStack, same.slot, same.frame, entry, trace]

theorem publicBodyEvents {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (loaded : Loaded os l g) (loaded' : Loaded os l' g') (same : SamePublic l l' g g')
    {s s' : Cpu} {m m' : Mem} {es es' : List Access} {cs cs' : List Call} {u : Update}
    (fr : FrameOnly g.machine s.mem) (fr' : FrameOnly g'.machine s'.mem)
    (legal : (machineCount g).toNat ≤ 12) (bound : ActionBound (machineCount g).toNat u)
    (result : BodyMemory g l u s m es cs) (result' : BodyMemory g' l' u s' m' es' cs') :
    es = es' := by
  cases result with
  | duplicate => cases result'; rfl
  | lower i s =>
    cases result'
    simp only [lowerOnlyEvents, same.entry, same.bodyStack, same.slot, same.count]
  | raise i s =>
    cases result'
    rw [same.entry, same.slot]
  | insert i s pre eq space pn index sp site =>
    cases result' with
    | insert _ _ pre' eq' space' pn' index' sp' site' =>
      rw [publicInsertEvents loaded loaded' same (eq.symm ▸ fr) (eq'.symm ▸ fr') sp sp' space space' index index',
        same.entry, same.bodyStack, same.count]
  | bridge i s sp site =>
    cases result' with
    | bridge _ _ sp' site' =>
      have cap : i+1 < (machineCount g).toNat := bound
      unfold bridgeBodyEvents
      rw [publicRemoveEvents loaded loaded' same fr fr' sp sp' (by omega), same.entry, same.bodyStack, same.slot, same.slot]

private theorem publicResultEvents {os : OS} {l l' : Load os.profile} {g g' : Guest}
    (loaded : Loaded os l g) (loaded' : Loaded os l' g') (same : SamePublic l l' g g')
    {t t' : Cpu} {es es' : List Access} {cs cs' : List Call}
    (first : ResultMemory l g es cs t) (second : ResultMemory l' g' es' cs' t') : es = es' := by
  cases first with
  | rejected invalid =>
    cases second with
    | rejected =>
      rw [publicCountEvents same, publicExitEvents same, same.entry]
    | recorded legal _ _ =>
      rw [← same.count] at legal
      omega
  | recorded legal fr body =>
    cases second with
    | rejected invalid =>
      rw [← same.count] at invalid
      omega
    | recorded _ fr' body' =>
      have update := publicAction loaded loaded' same legal
      have m := publicBodyEvents loaded loaded' same fr fr' legal (actionBound g) body (update.symm ▸ body')
      have scan := publicScan same legal 0 (machineCount g).toNat (by omega)
      rw [publicStartEvents same, publicExitEvents same, scan, m, update, same.count,
        same.entry, same.bodyStack, same.seen]

theorem executionConfidentialTrace (os : OS) : ConfidentialTrace (model os) := by
  intro l l' g g' es es' cs cs' t t' loaded loaded' run run' keyEq
  obtain ⟨_, _, _, actual, _, memory, _, _⟩ := executeReceiver loaded
  obtain ⟨_, _, _, actual', _, memory', _, _⟩ := executeReceiver loaded'
  exact (deterministic run.2.2 actual).1.trans
    ((publicResultEvents loaded loaded' (comparison loaded loaded' keyEq) memory memory').trans
      (deterministic run'.2.2 actual').1.symm)

theorem executionPublicTiming (os : OS) : PublicTiming (model os) := by
  intro l l' s s' es es' cs cs' t t' loaded loaded' run run' keyEq charge cost
  rw [executionConfidentialTrace os l l' s s' es es' cs cs' t t' loaded loaded' run run' keyEq]

end Quic.RecvPN.X86_64
