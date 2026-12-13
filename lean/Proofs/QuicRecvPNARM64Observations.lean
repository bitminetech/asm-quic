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

theorem publicWalk {os : OS} {l l' : Load os.profile} {s s' : Guest}
    (same : key (model os) l s = key (model os) l' s')
    (legal : (machineCount s).toNat ≤ 12) :
    (machineCount s').toNat ≤ 12 ∧ recvPlan s = recvPlan s' ∧ recvWalkEvents l s = recvWalkEvents l' s' := by
  have entry : l.actualEntry = l'.actualEntry := congrArg Public.entry same
  have space : s.layout.space.base = s'.layout.space.base := congrArg Public.space same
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
  exact ⟨legal', by simp [recvPlan, pn, ranges], by simp [recvWalkEvents, entry, space, pn, ranges]⟩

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

end Quic.RecvPN.ARM64
