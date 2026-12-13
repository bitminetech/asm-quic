import Proofs.QuicDerSigGetX86_64Sites

set_option maxRecDepth 10000
set_option maxHeartbeats 6500000

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address address_zero callReturn region slice)
open Quic.DerIntGet.X86_64 (ByteFrame)
open Quic.Put24.Contract (Load)

def firstCallTrace (p : Public) : List Access :=
  headerTrace p ++ firstSetupTrace p ++ [⟨address p.entry 121, none, some (p.sp - 80, 8)⟩]

def secondCallTrace (p : Public) : List Access :=
  nextGateTrace p ++ secondSetupTrace p ++ [⟨address p.entry 163, none, some (p.sp - 80, 8)⟩]

def firstIntegerTrace (p : Public) : List Access :=
  Quic.DerIntGet.X86_64.traceX86 (integerPublic p (address p.entry 126) 2 0)

def secondIntegerTrace (p : Public) (start : Nat) : List Access :=
  Quic.DerIntGet.X86_64.traceX86 (integerPublic p (address p.entry 168) start 32)

def acceptedTrace (p : Public) : List Access :=
  let next := integerNext p 2
  firstCallTrace p ++ firstIntegerTrace p ++
  (if next = 0 then nextGateTrace p ++ rejectMarkerTrace p
    else secondCallTrace p ++ secondIntegerTrace p next ++ finishTrace p (decide (integerNext p next = p.count))) ++
  publicationTrace p

structure PublishedResult (p : Public) (t : Cpu) : Prop where
  pc : t.rip = p.continuation
  sp : t.regs.rsp = p.sp + 8
  live : t.ms = none
  status : t.regs.rax = 0
  found : t.mem.readSize .q p.found = if (read p.bytes).found then 1 else 0
  r : ∀ r, (read p.bytes).r = some r → slice t.mem.read p.signature 32 = r
  s : ∀ s, (read p.bytes).s = some s → slice t.mem.read (address p.signature 32) 32 = s

structure NextInputs (p : Public) (s : Cpu) : Prop where
  saved : SavedWords p s
  count : (s.mem.readSize .q (frameAddress p)).toNat = p.count
  nextCapacity : (s.mem.readSize .q (address (frameAddress p) 16)).toNat = 8
  magnitudeCapacity : (s.mem.readSize .q (address (frameAddress p) 24)).toNat = 32

theorem nextInputsOfPrepared {p : Public} {s t : Cpu} {start slot : Nat}
    (prepared : Prepared p {s with regs := s.regs.set .rsp (s.regs.rsp - 8)} start slot)
    (saved : SavedWords p s)
    (keep : ∀ i, i+8 ≤ 72 → i+8 ≤ 32 ∨ 40 ≤ i →
      t.mem.readSize .q (address (frameAddress p) i) = s.mem.readSize .q (address (frameAddress p) i)) :
    NextInputs p t := by
  have beforePush := prepared.stack
  have count := prepared.count
  have next := prepared.nextCapacity
  have magnitude := prepared.magnitudeCapacity
  rw [beforePush, ← frameAsStack p 0] at count
  rw [beforePush, ← frameAsStack p 16] at next
  rw [beforePush, ← frameAsStack p 24] at magnitude
  refine ⟨⟨(keep 40 (by decide) (by decide)).trans saved.input,
    (keep 48 (by decide) (by decide)).trans saved.found,
    (keep 56 (by decide) (by decide)).trans saved.signature⟩, ?_, ?_, ?_⟩
  · rw [address_zero] at count
    rw [← address_zero (frameAddress p), keep 0 (by decide) (by decide), address_zero]
    exact count
  · rw [keep 16 (by decide) (by decide)]
    exact next
  · rw [keep 24 (by decide) (by decide)]
    exact magnitude

theorem nextInputsMemory {p : Public} {s t : Cpu} (h : NextInputs p s)
    (same : t.mem = s.mem) : NextInputs p t :=
  ⟨⟨by rw [same]; exact h.saved.input, by rw [same]; exact h.saved.found,
    by rw [same]; exact h.saved.signature⟩, by rw [same]; exact h.count,
    by rw [same]; exact h.nextCapacity, by rw [same]; exact h.magnitudeCapacity⟩

theorem executeFirst {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (registration : RegisteredInteger os)
    (enough : let p := key (os := os) l g.cpu; 8 ≤ p.foundCapacity ∧ 64 ≤ p.signatureCapacity)
    (bounded : let p := key (os := os) l g.cpu; 8 ≤ p.count ∧ p.count ≤ 72)
    (passes : sequencePassed (key (os := os) l g.cpu)) :
    let p := key (os := os) l g.cpu
    let q := integerPublic p (address p.entry 126) 2 0
    ∃ u t, WrapperRun (os := os) l (firstCallTrace p) g.cpu u ∧
      IntegerRun (os := os) l g 121 (firstIntegerTrace p) u t ∧
      Executes l.actualEntry (integerActual l) (firstIntegerTrace p) u t ∧
      t.rip = address p.entry 126 ∧ t.ms = none ∧ t.regs.rsp = frameAddress p ∧ Frame g.cpu t ∧
      IntegerOutput q t.mem ∧ ByteFrame (Quic.DerIntGet.Published q) u.mem t.mem ∧
      ByteFrame p.stackWritable.Contains g.cpu.mem u.mem ∧
      ByteFrame (LocalWrites p g.extents) g.cpu.mem t.mem ∧ NextInputs p t := by
  let p := key (os := os) l g.cpu
  obtain ⟨head, header, route, ready, scope, abi⟩ := validCapacityHeader h enough
  have bounds : ¬ (p.count < 8 ∨ 72 < p.count) := by
    change 8 ≤ p.count ∧ p.count ≤ 72 at bounded
    omega
  change head.rip = address p.entry (if p.count < 8 ∨ 72 < p.count then 193 else
    if sequencePassed p then 82 else 193) at route
  change sequencePassed p at passes
  have startPC : head.rip = address p.entry 82 := by simpa only [if_neg bounds, if_pos passes] using route
  obtain ⟨start, setup, pc, sp, live, abiSetup, prepared, saved, stackOnly⟩ :=
    prepareFirst h startPC ready scope
  obtain ⟨u, t, call, mapped, run, ret, remains, restored, abiInteger, output, writes, push, _, safe, keep⟩ :=
    mappedInteger h registration (site := 121) (Or.inl rfl) (Or.inl rfl)
      enough.2 pc live sp (stackOnly.mono (fun _ => Or.inl)) prepared
  have sites := appendSites (appendSites (headerSites p) (firstSetupSites p))
    (atSite p (by decide : 121 ∈ offsetsX86_64) none (some (p.sp - 80, 8)))
  exact ⟨u, t, wrapperRunOfSites h (append (append header setup) call) sites, mapped, run,
    ret, remains, restored, abi.trans (abiSetup.trans abiInteger), output, writes, stackOnly.trans push,
    safe, nextInputsOfPrepared prepared saved keep⟩

theorem executeSecond {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    (registration : RegisteredInteger os) {s : Cpu}
    (enough : 64 ≤ (key (os := os) l g.cpu).signatureCapacity)
    (pc : s.rip = address l.actualEntry 126) (live : s.ms = none)
    (sp : s.regs.rsp = frameAddress (key (os := os) l g.cpu))
    (safe : ByteFrame (LocalWrites (key (os := os) l g.cpu) g.extents) g.cpu.mem s.mem)
    (args : NextInputs (key (os := os) l g.cpu) s)
    (nonzero : let p := key (os := os) l g.cpu; (s.mem.readSize .q (address (frameAddress p) 32)).toNat ≠ 0) :
    let p := key (os := os) l g.cpu
    let start := (s.mem.readSize .q (address (frameAddress p) 32)).toNat
    let q := integerPublic p (address p.entry 168) start 32
    ∃ u t, WrapperRun (os := os) l (secondCallTrace p) s u ∧
      IntegerRun (os := os) l g 163 (secondIntegerTrace p start) u t ∧
      Executes l.actualEntry (integerActual l) (secondIntegerTrace p start) u t ∧
      t.rip = address p.entry 168 ∧ t.ms = none ∧ t.regs.rsp = frameAddress p ∧ Frame s t ∧
      IntegerOutput q t.mem ∧ ByteFrame (Quic.DerIntGet.Published q) u.mem t.mem ∧
      ByteFrame p.stackWritable.Contains s.mem u.mem ∧
      ByteFrame (LocalWrites p g.extents) g.cpu.mem t.mem ∧ NextInputs p t := by
  let p := key (os := os) l g.cpu
  obtain ⟨intermediate, gate, route, next, same, stack, active, gateABI⟩ := nextGate h pc live sp safe
  have ready : intermediate.rip = address p.entry 136 := by simpa only [if_neg nonzero] using route
  have atSetup := nextInputsMemory args same
  have safeSetup : ByteFrame (LocalWrites p g.extents) g.cpu.mem intermediate.mem := same.symm ▸ safe
  obtain ⟨start, setup, pcCall, spCall, liveCall, setupABI, prepared, saved, localScope, scope⟩ :=
    prepareSecond h ready active stack atSetup.saved atSetup.count atSetup.nextCapacity atSetup.magnitudeCapacity safeSetup
  obtain ⟨u, t, call, mapped, run, ret, remains, restored, abiInteger, output, writes, push, _, fullScope, keep⟩ :=
    mappedInteger h registration (site := 163) (Or.inr rfl) (Or.inr rfl)
      enough pcCall liveCall spCall scope prepared
  have sites := appendSites (appendSites (nextGateSites p) (secondSetupSites p))
    (atSite p (by decide : 163 ∈ offsetsX86_64) none (some (p.sp - 80, 8)))
  have wrapper := wrapperRunOfSites h (append (append gate setup) call) sites
  have transported : ByteFrame p.stackWritable.Contains s.mem u.mem := by
    rw [← same]
    exact localScope.trans push
  have assembled := nextInputsOfPrepared prepared saved keep
  rw [next] at mapped run output writes
  exact ⟨u, t, wrapper, mapped, run, ret, remains, restored, gateABI.trans (setupABI.trans abiInteger),
    output, writes, transported, fullScope, assembled⟩

end Quic.DerSigGet.X86_64
