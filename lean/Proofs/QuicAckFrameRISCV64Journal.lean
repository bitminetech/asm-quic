import Proofs.QuicAckFrameRISCV64Admit

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)

/-- The callee theorem identifies the complete observed trace by these public
    inputs. Any two witnesses for this predicate have the same trace. -/
def Reports (p : Profile) (b : Buffers) (ret : Address) (v : Varint) (log : CallLog) :=
  ∃ s : Vput.RISCV64.EntryContext, Vput.RISCV64.Entry s ∧ s.base = b.child .put ∧
    s.input = b.work p ∧
    s.capacity = b.cap p ∧
    s.output = b.out p ∧
    s.target = ret ∧
    Vput.RISCV64.value s = number v ∧ Vput.RISCV64.available s = 8 ∧
    Vput.RISCV64.observations s = some log

noncomputable def putLog (p : Profile) (b : Buffers) (ret : Address) (v : Varint) :=
  Classical.epsilon (Reports p b ret v)

theorem Reports.unique {p : Profile} {b : Buffers} {ret : Address} {log : CallLog}
    (h : Reports p b ret v log) : log = putLog p b ret v := by
  have u : Reports p b ret v (putLog p b ret v) := Classical.epsilon_spec (Exists.intro log h)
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

theorem Prepared.execute (h : Prepared a k v s) (e : Loaded l a) (z : Environment a) :
    let log := putLog .linuxRV a.b (continuation (a.calls k)) v
    ∃ t, Route engine .linuxRV a.b (children a z) [.nested .put log] s t ∧

      ∃ status mode, let c := putContext a z s status mode
        Vput.RISCV64.LoadedEntry (a.calls k) c ∧ Vput.RISCV64.final c = .ok (some log) t := by
  intro log
  obtain ⟨status,mode,grant⟩ := h.granted e z
  let c := putContext a z s status mode
  have entry : Vput.RISCV64.Entry c := grant.core
  obtain ⟨u,es,ran⟩ := Vput.RISCV64.equal.terminationAndBounds c entry
  obtain ⟨num,len⟩ := h.data (status := status) (mode := mode) e z
  have report : Reports .linuxRV a.b (continuation (a.calls k)) v es :=
    ⟨c,entry,rfl,rfl,rfl,rfl,h.target,num,len,by rw [Vput.RISCV64.observations,ran]⟩
  have eq : es = log := report.unique
  rw [eq] at ran
  have checked := Vput.RISCV64.linux_equal
  have scope := checked.memoryBounds.2 (a.calls k) c u log grant ran
  dsimp only at scope
  rw [e.bound.child k] at scope
  have bound := checked.terminationAndBounds.2 c
  refine ⟨u,.call .put h.pc ⟨status,mode,log,ran⟩
    ⟨k,status,mode,grant,ran,scope,bound⟩ ?_,status,mode,grant,ran⟩
  rintro t ⟨_,_,other,last⟩
  change Vput.RISCV64.final c = .ok (some other) t at last
  rw [ran] at last
  cases last
  rfl

end Quic.AckFrame.RISCV64
