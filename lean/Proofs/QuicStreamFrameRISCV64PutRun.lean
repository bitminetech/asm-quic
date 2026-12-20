import Proofs.QuicVputRISCV64Baseline
import Proofs.QuicStreamFrameBinding
import Expected.QuicStreamFrameRISCV64PutCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Select

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {j : Field} {t : RAMMachine}
open Quic.Put24.Contract (Profile)

/-- The callee theorem identifies the complete observed trace by these public
    inputs. Any two witnesses for this predicate have the same trace. -/
def PutReports (p : Profile) (b : Buffers) (ret : Address) (j : Field) (log : PutLog) :=
  ∃ s : Vput.RISCV64.EntryContext, Vput.RISCV64.Entry s ∧ s.base = b.child .varint ∧
    s.input = j.input b ∧
    s.capacity = Field.cap p b ∧
    s.output = j.out p b ∧
    s.target = ret ∧
    Vput.RISCV64.value s = (j.number b.q).toBitVec ∧ Vput.RISCV64.available s = 8 ∧
    Vput.RISCV64.observations s = some log

noncomputable def putLog (p : Profile) (b : Buffers) (ret : Address) (j : Field) :=
  Classical.epsilon (PutReports p b ret j)

theorem PutReports.unique {p : Profile} {b : Buffers} {ret : Address} {log : PutLog}
    (h : PutReports p b ret j log) : log = putLog p b ret j := by
  have u : PutReports p b ret j (putLog p b ret j) := Classical.epsilon_spec (Exists.intro log h)
  obtain ⟨s,sentry,sbase,sarg,scap,sout,slink,snum,slen,srun⟩ := h
  obtain ⟨t,tentry,tbase,targ,tcap,tout,tlink,tnum,tlen,trun⟩ := u
  have same := Vput.RISCV64.equal.publicControlAndAddresses s t sentry tentry
    ⟨sbase.trans tbase.symm,
     sarg.trans targ.symm,
     scap.trans tcap.symm,
     sout.trans tout.symm,
     slink.trans tlink.symm,
     congrArg Vput.widthClass (snum.trans tnum.symm),
     slen.trans tlen.symm⟩
  exact Option.some.inj (srun.symm.trans (same.trans trun))

theorem runPut (e : Loaded l a) (ring : Load .linuxRV) (rest : Children RAMMachine)
    (z : PutImage a) (status : BitVec 64) (mode : SATPMode)
    (grant : Vput.RISCV64.LoadedEntry (a.calls (j.site .linuxRV)) (putContext j a z s status mode))
    (pc : engine.pc s = some (a.b.child .varint))
    (link : reg s .x1 = continuation (a.calls (j.site .linuxRV)))
    (num : Vput.RISCV64.value (putContext j a z s status mode) = (j.number a.b.q).toBitVec)
    (len : Vput.RISCV64.available (putContext j a z s status mode) = 8) :
    let log := putLog .linuxRV a.b (continuation (a.calls (j.site .linuxRV))) j
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring (varintChildren a z rest))
      [.nested .varint (.inr (.inl log))] s t ∧
      Vput.RISCV64.final (putContext j a z s status mode) = .ok (some log) t := by
  intro log
  let c := (putContext j a z s status mode)
  have entry : Vput.RISCV64.Entry c := grant.core
  obtain ⟨u,es,ran⟩ := Vput.RISCV64.equal.terminationAndBounds c entry
  have report : PutReports .linuxRV a.b (continuation (a.calls (j.site .linuxRV))) j es :=
    ⟨c,entry,rfl,rfl,rfl,rfl,link,num,len,by rw [Vput.RISCV64.observations,ran]⟩
  have eq : es = log := report.unique
  rw [eq] at ran
  have checked := Vput.RISCV64.linux_equal
  have scope := checked.memoryBounds.2 (a.calls (j.site .linuxRV)) c u log grant ran
  dsimp only at scope
  rw [← j.target e.located] at scope
  have bound := checked.terminationAndBounds.2 c
  have arg : c.input = reg s .x10 := by
    have ptr : s.regs.get? .x10 = some c.input := entry.inputReg
    simp [reg,ptr]
  have cap : c.capacity = reg s .x11 := by
    have ptr : s.regs.get? .x11 = some c.capacity := entry.capacityReg
    simp [reg,ptr]
  refine ⟨u,.call .varint (Field.present _) pc ⟨c,log,rfl,rfl,arg,cap,ran⟩
    ⟨j,status,mode,grant,ran,scope,bound⟩ ?_,ran⟩
  rintro t ⟨d,other,init,map,inp,capacity,last⟩
  have same : Vput.RISCV64.fuel d = Vput.RISCV64.fuel c := by
    have val : Vput.RISCV64.value d = Vput.RISCV64.value c := by
      rw [Vput.RISCV64.value,Vput.RISCV64.value,map,inp,arg];rfl
    have avail : Vput.RISCV64.available d = Vput.RISCV64.available c := by
      rw [Vput.RISCV64.available,Vput.RISCV64.available,map,capacity,cap];rfl
    simp only [Vput.RISCV64.fuel,val,avail]
  rw [Vput.RISCV64.final,same,init] at last
  change Vput.RISCV64.final c = .ok (some other) t at last
  rw [ran] at last
  cases last
  rfl

end Quic.StreamFrame.RISCV64
