import Proofs.QuicRecvPNX86Refines

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

private theorem callSites {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    Linked.insertCall l = addr l.actualEntry 226 ∧ Linked.removeCall l = addr l.actualEntry 162 := by
  rw [l.entryIdentity, loaded.identity.1]
  cases os <;> simp [Linked.insertCall, Linked.removeCall, Linked.binding, OS.profile, addr] <;> bv_omega

private theorem frameAlignment {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    (frame g.machine).toNat % 16 = 8 := by
  have base := loaded.geom.stackBase
  have aligned := loaded.geom.stackAligned
  rw [frameBytes] at base
  have congruence : g.machine.regs.rsp.toNat % 16 = 8 := by cases os <;> exact aligned
  rw [frameNatural loaded]
  omega

private theorem localAligned {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} (fit : i + 8 ≤ 96) (aligned : i % 8 = 0) :
    (addr (frame g.machine) i).toNat % 8 = 0 ∧
      Fits (localStack os.profile g.machine.regs.rsp) (addr (frame g.machine) i) 8 := by
  have field := frameWordAddress loaded i fit
  refine ⟨?_, by rw [frameLocal]; exact field⟩
  have valid := frameValid loaded
  change (frame g.machine).toNat + 96 ≤ 2^64 at valid
  rw [addrValue _ _ (by omega)]
  have sp := frameAlignment loaded
  omega

private theorem inputCount {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    (view (model os) g).count = (machineCount g).toNat := actionCount loaded

private theorem inputPN (os : OS) (g : Guest) :
    (view (model os) g).pn = (machinePacket g).toNat := actionPacket g

private theorem callLength (os : OS) : os.profile.callLength = 5 := by cases os <;> rfl

private theorem alignedEnabled (os : OS) :
    (if x86Profile os.profile then 8 else 0) = 8 := by cases os <;> rfl

private theorem insertCalls {os : OS} (l : Load os.profile) (s t : Cpu)
    (target : t.rip = Linked.insertEntry l) :
    callsAt l (row ⟨62, by decide⟩) s t =
      [⟨.insert, Linked.insertEntry l, s.rip, t.mem.readSize .q t.regs.rsp, t.regs.rsp,
        t.regs.rdi, t.regs.rsi, t.regs.rdx, (Quic.RangeInsert.X86_64.count t).toNat,
        (Quic.RangeInsert.X86_64.index t).toNat, (Quic.RangeInsert.X86_64.packet t).toNat⟩] := by
  change [(⟨if t.rip == Linked.insertEntry l then .insert else .remove, t.rip, s.rip,
    t.mem.readSize .q t.regs.rsp, t.regs.rsp, t.regs.rdi, t.regs.rsi,
    if t.rip == Linked.insertEntry l then t.regs.rdx else 0,
    (Quic.RangeInsert.X86_64.count t).toNat, (Quic.RangeInsert.X86_64.index t).toNat,
    if t.rip == Linked.insertEntry l then
      (t.mem.readSize .q (if t.rip == Linked.insertEntry l then t.regs.rdx else 0)).toNat else (0 : Nat)⟩ : Call)] = _
  rw [target]
  simp [Quic.RangeInsert.X86_64.packet]

private theorem removeCalls {os : OS} (l : Load os.profile) (s t : Cpu)
    (distinct : (t.rip == Linked.insertEntry l) = false) :
    callsAt l (row ⟨45, by decide⟩) s t =
      [⟨.remove, t.rip, s.rip, t.mem.readSize .q t.regs.rsp, t.regs.rsp,
        t.regs.rdi, t.regs.rsi, 0, (Quic.RangeRemove.X86_64.count t).toNat,
        (Quic.RangeRemove.X86_64.index t).toNat, 0⟩] := by
  change [(⟨if t.rip == Linked.insertEntry l then .insert else .remove, t.rip, s.rip,
    t.mem.readSize .q t.regs.rsp, t.regs.rsp, t.regs.rdi, t.regs.rsi,
    if t.rip == Linked.insertEntry l then t.regs.rdx else 0,
    (Quic.RangeRemove.X86_64.count t).toNat, (Quic.RangeRemove.X86_64.index t).toNat,
    if t.rip == Linked.insertEntry l then
      (t.mem.readSize .q (if t.rip == Linked.insertEntry l then t.regs.rdx else 0)).toNat
      else (0 : Nat)⟩ : Call)] = _
  rw [distinct]
  rfl

private theorem normalInsertReady {os : OS} (l : Load os.profile) (g : Guest) (s t : Cpu)
    (space : t.regs.rdi = g.layout.space.base)
    (count : (Quic.RangeInsert.X86_64.count t).toNat = (view (model os) g).count)
    (legal : (Quic.RangeInsert.X86_64.count t).toNat ≤ capacity)
    (sp : t.regs.rsp.toNat % 16 = if x86Profile os.profile then 8 else 0)
    (idxAlign : t.regs.rsi.toNat % 8 = 0 ∧ Fits (localStack os.profile g.machine.regs.rsp) t.regs.rsi 8)
    (pc : s.rip = Linked.insertCall l)
    (link : t.mem.readSize .q t.regs.rsp = addr (Linked.insertCall l) os.profile.callLength)
    (index : (Quic.RangeInsert.X86_64.index t).toNat ≤ (Quic.RangeInsert.X86_64.count t).toNat)
    (pnAlign : t.regs.rdx.toNat % 8 = 0 ∧ Fits (localStack os.profile g.machine.regs.rsp) t.regs.rdx 8)
    (pn : (Quic.RangeInsert.X86_64.packet t).toNat = (view (model os) g).pn) :
    ∀ c ∈ [⟨.insert, Linked.insertEntry l, s.rip, t.mem.readSize .q t.regs.rsp, t.regs.rsp,
      t.regs.rdi, t.regs.rsi, t.regs.rdx, (Quic.RangeInsert.X86_64.count t).toNat,
      (Quic.RangeInsert.X86_64.index t).toNat, (Quic.RangeInsert.X86_64.packet t).toNat⟩],
      CallReady l g.layout g.machine.regs.rsp (view (model os) g) c := by
  intro c mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨space, count, legal, sp, idxAlign.1, idxAlign.2, rfl, pc, link, index, pnAlign.1, pnAlign.2, pn⟩

private theorem normalRemoveReady {os : OS} (l : Load os.profile) (g : Guest) (s t : Cpu)
    (space : t.regs.rdi = g.layout.space.base)
    (count : (Quic.RangeRemove.X86_64.count t).toNat = (view (model os) g).count)
    (legal : (Quic.RangeRemove.X86_64.count t).toNat ≤ capacity)
    (sp : t.regs.rsp.toNat % 16 = if x86Profile os.profile then 8 else 0)
    (idxAlign : t.regs.rsi.toNat % 8 = 0 ∧ Fits (localStack os.profile g.machine.regs.rsp) t.regs.rsi 8)
    (target : t.rip = Linked.removeEntry l) (pc : s.rip = Linked.removeCall l)
    (link : t.mem.readSize .q t.regs.rsp = addr (Linked.removeCall l) os.profile.callLength)
    (index : (Quic.RangeRemove.X86_64.index t).toNat < (Quic.RangeRemove.X86_64.count t).toNat) :
    ∀ c ∈ [⟨.remove, t.rip, s.rip, t.mem.readSize .q t.regs.rsp, t.regs.rsp,
      t.regs.rdi, t.regs.rsi, 0, (Quic.RangeRemove.X86_64.count t).toNat,
      (Quic.RangeRemove.X86_64.index t).toNat, 0⟩],
      CallReady l g.layout g.machine.regs.rsp (view (model os) g) c := by
  intro c mem
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨space, count, legal, sp, idxAlign.1, idxAlign.2, target, pc, link, index⟩

private theorem insertPreconditions {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {pre : Cpu} {i : Nat} (fr : FrameOnly g.machine pre.mem) (stack : pre.regs.rsp = bodyStack g)
    (legal : (machineCount g).toNat ≤ 12) (within : i ≤ (machineCount g).toNat)
    (space : pre.regs.r12 = g.layout.space.base) (packet : pre.regs.r13 = machinePacket g)
    (cursor : pre.regs.rsi = BitVec.ofNat 64 i) (site : pre.rip = addr l.actualEntry 203) :
    ∀ c ∈ callsAt l (row ⟨62, by decide⟩) (insertArguments g pre) (insertLinked g l pre),
      CallReady l g.layout g.machine.regs.rsp (view (model os) g) c := by
  let a := insertArguments g pre
  let t := insertLinked g l pre
  have sp : t.regs.rsp = frame g.machine := by
    change pre.regs.rsp - 8 = _
    rw [stack, bodyStackBottom]
  have base : t.regs.rdi = g.layout.space.base := space
  have ct : Quic.RangeInsert.X86_64.count t = machineCount g := by
    change t.mem.readSize .q (t.regs.rdi + 72) = _
    rw [base]
    exact countOfFrame loaded (insertFrame loaded fr stack)
  obtain ⟨idx, pn⟩ := insertWords loaded (l := l) stack
  have idxNat : (Quic.RangeInsert.X86_64.index t).toNat = i := by
    rw [idx, cursor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have pnNat : (Quic.RangeInsert.X86_64.packet t).toNat = (machinePacket g).toNat := by
    rw [pn, packet]
  have pc : a.rip = Linked.insertCall l := by
    change (addr (addr (addr (addr (addr pre.rip 5) 5) 3) 5) 5) = _
    rw [site, (callSites loaded).1]
    simp only [address_add]
  have link : t.mem.readSize .q t.regs.rsp = addr (Linked.insertCall l) os.profile.callLength := by
    change (a.mem.writeSize .q (a.regs.rsp - 8) (addr a.rip 5)).readSize .q (a.regs.rsp - 8) = _
    rw [wordOn, pc, callLength]
  change ∀ c ∈ callsAt l (row ⟨62, by decide⟩) a t, _
  rw [insertCalls l a t rfl]
  apply normalInsertReady l g a t base
    ((congrArg BitVec.toNat ct).trans (inputCount loaded).symm)
    ((congrArg BitVec.toNat ct).symm ▸ legal)
    (sp.symm ▸ (alignedEnabled os).symm ▸ frameAlignment loaded)
    (localAligned loaded (i := 24) (by decide) (by decide)) pc link
    (by rw [idxNat, ct]; exact within)
    (localAligned loaded (i := 32) (by decide) (by decide))
    (pnNat.trans (inputPN os g).symm)

private theorem removePreconditions {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {pre : Cpu} {i : Nat} (fr : FrameOnly g.machine pre.mem) (stack : pre.regs.rsp = bodyStack g)
    (legal : (machineCount g).toNat ≤ 12) (within : i+1 < (machineCount g).toNat)
    (site : (lowerBridgeCheck l g i pre).rip = addr l.actualEntry 146) :
    ∀ c ∈ callsAt l (row ⟨45, by decide⟩) (bridgeArguments g i (lowerBridgeCheck l g i pre))
        (removeLinked g l i pre),
      CallReady l g.layout g.machine.regs.rsp (view (model os) g) c := by
  let q := lowerBridgeCheck l g i pre
  let a := bridgeArguments g i q
  let t := removeLinked g l i pre
  have sp : t.regs.rsp = frame g.machine := by
    change pre.regs.rsp - 8 = _
    rw [stack, bodyStackBottom]
  have base : t.regs.rdi = g.layout.space.base := rfl
  obtain ⟨ct, idx⟩ := bridgeWords loaded (l := l) (i := i) stack (by omega) fr
  have idxNat : (Quic.RangeRemove.X86_64.index t).toNat = i+1 := by
    rw [idx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have pc : a.rip = Linked.removeCall l := by
    change (addr (addr (addr (addr q.rip 3) 3) 5) 5) = _
    rw [show q.rip = _ from site, (callSites loaded).2]
    simp only [address_add]
  have link : t.mem.readSize .q t.regs.rsp = addr (Linked.removeCall l) os.profile.callLength := by
    change (a.mem.writeSize .q (a.regs.rsp - 8) (addr a.rip 5)).readSize .q (a.regs.rsp - 8) = _
    rw [wordOn, pc, callLength]
  have distinct : (t.rip == Linked.insertEntry l) = false := by
    change (Linked.removeEntry l == Linked.insertEntry l) = false
    rw [removeBinding loaded, insertBinding loaded]
    apply beq_eq_false_iff_ne.mpr
    unfold addr
    bv_omega
  change ∀ c ∈ callsAt l (row ⟨45, by decide⟩) a t, _
  rw [removeCalls l a t distinct]
  apply normalRemoveReady l g a t base
    ((congrArg BitVec.toNat ct).trans (inputCount loaded).symm)
    ((congrArg BitVec.toNat ct).symm ▸ legal)
    (sp.symm ▸ (alignedEnabled os).symm ▸ frameAlignment loaded)
    (localAligned loaded (i := 32) (by decide) (by decide)) rfl pc link
    (by rw [idxNat, ct]; exact within)

private theorem bodyPreconditions {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} {m : Mem} {u : Update} {es : List Access} {cs : List Call} (fr : FrameOnly g.machine s.mem)
    (legal : (machineCount g).toNat ≤ 12) (bound : ActionBound (machineCount g).toNat u)
    (body : BodyMemory g l u s m es cs) :
    ∀ c ∈ cs, CallReady l g.layout g.machine.regs.rsp (view (model os) g) c := by
  cases body with
  | duplicate | lower | raise => simp
  | insert i pre args same space packet cursor stack site =>
    exact insertPreconditions loaded (same.symm ▸ fr) stack legal bound space packet cursor site
  | bridge i pre stack site =>
    exact removePreconditions loaded fr stack legal bound site

theorem executionCallReady (os : OS) :
    Across (model os) (fun l s _ cs _ =>
      ∀ c ∈ cs, CallReady l s.layout s.machine.regs.rsp (view (model os) s) c) := by
  intro l g es cs t loaded run
  obtain ⟨_, actualCalls, _, actual, _, memory, _, _⟩ := executeReceiver loaded
  have same := (deterministic run.2.2 actual).2.1
  rw [same]
  cases memory with
  | rejected => simp
  | recorded legal prep body => exact bodyPreconditions loaded prep legal (actionBound g) body

end Quic.RecvPN.X86_64
