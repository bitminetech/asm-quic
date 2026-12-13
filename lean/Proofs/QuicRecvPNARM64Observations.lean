import Proofs.QuicRecvPNARM64Bytes

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

theorem duplicateTrace {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {es cs t} (run : (model os).run l s es cs t)
    (legal : (machineCount s).toNat ≤ 12)
    (duplicate : (recvPlan s).2 = .duplicate) :
    es = ((baseEvents l s ++ recvWalkEvents l s) ++
      duplicateStoreEvents l.actualEntry s.layout.seen.base) ++ returnEvents l s ∧ cs = [] := by
  obtain ⟨actual, ran, _⟩ := duplicateExecution loaded legal duplicate
  obtain ⟨trace, calls, _⟩ := deterministic run.2.2 ran
  exact ⟨trace, calls⟩

theorem publicBaseEvents {os : OS} {l l' : Load os.profile} {s s' : Guest}
    (same : key (model os) l s = key (model os) l' s') :
    baseEvents l s = baseEvents l' s' ∧ returnEvents l s = returnEvents l' s' := by
  have entry : l.actualEntry = l'.actualEntry := congrArg Public.entry same
  have stack : s.machine.sp = s'.machine.sp := congrArg Public.stack same
  have space : s.layout.space.base = s'.layout.space.base := congrArg Public.space same
  have packet : s.layout.packet.base = s'.layout.packet.base := congrArg Public.packet same
  have count : (view (model os) s).count = (view (model os) s').count :=
    congrArg (fun p : Public => p.ack.count) same
  rw [resultCount, resultCount] at count
  simp [baseEvents, returnEvents, entry, stack, space, packet, count]

theorem publicACKWords {os : OS} {l l' : Load os.profile} {s s' : Guest}
    (same : key (model os) l s = key (model os) l' s')
    (legal : (machineCount s).toNat ≤ 12) :
    machineCount s = machineCount s' ∧ machinePacket s = machinePacket s' ∧
      machineRanges s = machineRanges s' := by
  have count : (view (model os) s).count = (view (model os) s').count :=
    congrArg (fun p : Public => p.ack.count) same
  rw [resultCount, resultCount] at count
  have legal' : (machineCount s').toNat ≤ 12 := count ▸ legal
  have packet : (machinePacket s).toNat = (machinePacket s').toNat := by
    rw [readPacketBytes, readPacketBytes]
    exact congrArg (fun p : Public => p.ack.pn) same
  have pn := BitVec.eq_of_toNat_eq packet
  have ranges : (view (model os) s).ranges = (view (model os) s').ranges :=
    congrArg (fun p : Public => p.ack.ranges) same
  change ((if readWord (entryBytes s) (s.layout.space.base.toNat + countOffset) ≤ capacity
      then decode (entryBytes s) s.layout.space.base.toNat (readWord (entryBytes s)
        (s.layout.space.base.toNat + countOffset)) else []) =
    (if readWord (entryBytes s') (s'.layout.space.base.toNat + countOffset) ≤ capacity
      then decode (entryBytes s') s'.layout.space.base.toNat (readWord (entryBytes s')
        (s'.layout.space.base.toNat + countOffset)) else [])) at ranges
  rw [← readCountBytes, ← readCountBytes, if_pos (show _ ≤ capacity from legal), if_pos (show _ ≤ capacity from legal')] at ranges
  change machineRanges s = machineRanges s' at ranges
  exact ⟨BitVec.eq_of_toNat_eq count, pn, ranges⟩

theorem publicWalk {os : OS} {l l' : Load os.profile} {s s' : Guest}
    (same : key (model os) l s = key (model os) l' s')
    (legal : (machineCount s).toNat ≤ 12) :
    (machineCount s').toNat ≤ 12 ∧ recvPlan s = recvPlan s' ∧ recvWalkEvents l s = recvWalkEvents l' s' := by
  have entry : l.actualEntry = l'.actualEntry := congrArg Public.entry same
  have space : s.layout.space.base = s'.layout.space.base := congrArg Public.space same
  obtain ⟨count, packet, ranges⟩ := publicACKWords same legal
  exact ⟨count ▸ legal, by simp [recvPlan, packet, ranges],
    by simp [recvWalkEvents, entry, space, packet, ranges]⟩

theorem invalidTrace {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {es cs t} (run : (model os).run l s es cs t)
    (bad : 12 < (machineCount s).toNat) :
    es = (baseEvents l s ++ [plain l.actualEntry 248]) ++ returnEvents l s ∧ cs = [] := by
  obtain ⟨_, ran, _⟩ := invalidExecution loaded bad
  obtain ⟨trace, calls, _⟩ := deterministic run.2.2 ran
  exact ⟨trace, calls⟩

theorem publicRejectOrDuplicate {os : OS} {l l' : Load os.profile} {s s' : Guest}
    {es cs t es' cs' t'} (loaded : Loaded os l s) (loaded' : Loaded os l' s')
    (run : (model os).run l s es cs t) (run' : (model os).run l' s' es' cs' t')
    (same : key (model os) l s = key (model os) l' s')
    (path : 12 < (machineCount s).toNat ∨
      (machineCount s).toNat ≤ 12 ∧ (recvPlan s).2 = .duplicate) : es = es' := by
  have entry : l.actualEntry = l'.actualEntry := congrArg Public.entry same
  obtain ⟨start, finish⟩ := publicBaseEvents same
  rcases path with bad | ⟨legal, dup⟩
  · have count : (view (model os) s).count = (view (model os) s').count :=
      congrArg (fun p : Public => p.ack.count) same
    rw [resultCount, resultCount] at count
    rw [(invalidTrace loaded run bad).1, (invalidTrace loaded' run' (count ▸ bad)).1, start, finish, entry]
  · obtain ⟨legal', plan, walk⟩ := publicWalk same legal
    have dup' := congrArg Prod.snd plan |>.symm.trans dup
    have seen : s.layout.seen.base = s'.layout.seen.base := congrArg Public.seen same
    rw [(duplicateTrace loaded run legal dup).1, (duplicateTrace loaded' run' legal' dup').1,
      start, finish, walk, entry, seen]

private theorem publicSlide {os : OS} {l l' : Load os.profile}
    (id : Linked.identity l) (id' : Linked.identity l') (entry : l.actualEntry = l'.actualEntry) :
    l.slide = l'.slide := by
  rw [l.entryIdentity, l'.entryIdentity, id.1, id'.1] at entry
  bv_omega

private theorem publicLower {os : OS} {l l' : Load os.profile} {s s' : Guest}
    (id : Linked.identity l) (id' : Linked.identity l')
    (same : key (model os) l s = key (model os) l' s')
    (legal : (machineCount s).toNat ≤ 12) (i : Nat) :
    lowerTrace l s i = lowerTrace l' s' i := by
  have entry : l.actualEntry = l'.actualEntry := congrArg Public.entry same
  have stack : s.machine.sp = s'.machine.sp := congrArg Public.stack same
  have space : s.layout.space.base = s'.layout.space.base := congrArg Public.space same
  have slide := publicSlide id id' entry
  obtain ⟨count, packet, ranges⟩ := publicACKWords same legal
  by_cases last : (machineCount s).toNat ≤ i+1
  · simp [lowerTrace, entry, space, ← count, last]
  have active : i+1 < (machineRanges s).length := by rw [rangeLength]; omega
  have active' : i+1 < (machineRanges s').length := ranges ▸ active
  have pair := rangeWordsAt s (i+1) active
  have pair' := rangeWordsAt s' (i+1) active'
  have samePair : rangeWords (machineRanges s)[i+1] = rangeWords (machineRanges s')[i+1] := by
    congr 1
    have lookup := congrArg (fun xs : List Range => xs[i+1]?) ranges
    dsimp only at lookup
    rw [List.getElem?_eq_getElem active, List.getElem?_eq_getElem active'] at lookup
    exact Option.some.inj lookup
  rw [pair, pair'] at samePair
  have endpoint : s.machine.mem.read64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (i+1) + 8#64) =
      s'.machine.mem.read64 (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base (i+1) + 8#64) := by
    rw [space]
    have endpoint := congrArg Prod.snd samePair
    rw [space] at endpoint
    exact endpoint
  have target : Linked.removeEntry l = Linked.removeEntry l' := by simp [Linked.removeEntry, slide]
  simp [lowerTrace, entry, stack, ← space, ← count, packet, last, removeTrace, target]
  rw [endpoint]

theorem publicLegalSuffix {os : OS} {l l' : Load os.profile} {s s' : Guest}
    (id : Linked.identity l) (id' : Linked.identity l')
    (same : key (model os) l s = key (model os) l' s')
    (legal : (machineCount s).toNat ≤ 12) :
    legalSuffix l s = legalSuffix l' s' := by
  have entry : l.actualEntry = l'.actualEntry := congrArg Public.entry same
  have stack : s.machine.sp = s'.machine.sp := congrArg Public.stack same
  have space : s.layout.space.base = s'.layout.space.base := congrArg Public.space same
  have seen : s.layout.seen.base = s'.layout.seen.base := congrArg Public.seen same
  have slide := publicSlide id id' entry
  have target : Linked.insertEntry l = Linked.insertEntry l' := by simp [Linked.insertEntry, slide]
  obtain ⟨_, plan, _⟩ := publicWalk same legal
  obtain ⟨count, _, _⟩ := publicACKWords same legal
  have route : routeTrace l s = routeTrace l' s' := by
    have lower := publicLower id id' same legal (recvPlan s).1
    simp only [routeTrace, ← plan]
    cases (recvPlan s).2 <;> simp [entry, stack, space, count, target, insertTrace, lower]
  simp [legalSuffix, route, entry, stack, seen, plan]

theorem executionConfidentialTrace (os : OS) : ConfidentialTrace (model os) := by
  intro l l' s s' es es' cs cs' t t' loaded loaded' run run' same
  by_cases legal : (machineCount s).toNat ≤ 12
  · obtain ⟨legal', _, walk⟩ := publicWalk same legal
    obtain ⟨_, _, _, r, _, _, _, _, _, _, suffix, _⟩ := legalExecution loaded legal
    obtain ⟨_, _, _, r', _, _, _, _, _, _, suffix', _⟩ := legalExecution loaded' legal'
    have base := (publicBaseEvents same).1
    have rest := publicLegalSuffix loaded.identity loaded'.identity same legal
    rw [(deterministic run.2.2 r).1, (deterministic run'.2.2 r').1, suffix, suffix', walk, rest]
    exact congrArg (fun start => (start ++ recvWalkEvents l' s') ++ legalSuffix l' s') base
  · exact publicRejectOrDuplicate loaded loaded' run run' same (Or.inl (Nat.lt_of_not_ge legal))

theorem executionPublicTiming (os : OS) : PublicTiming (model os) := by
  intro l l' s s' es es' cs cs' t t' loaded loaded' run run' same charge cost
  rw [executionConfidentialTrace os l l' s s' es es' cs cs' t t' loaded loaded' run run' same]

end Quic.RecvPN.ARM64
