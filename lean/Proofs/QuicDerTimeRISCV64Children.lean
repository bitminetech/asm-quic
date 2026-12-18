import Proofs.QuicDerDigitsRISCV64
import Expected.QuicDerTimeRISCV64Children

noncomputable section
namespace Quic.DerTime.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered

open Quic.DerDigits.RISCV64
open Quic.RISCV64.WordRAM

theorem traceLength (p : DerDigits.Public) (small : p.bytes.length ≤ 4) :
    (trace p).length ≤ 51 := by
  have h := loopBound p.entry p.span p.bytes
  simp only [trace,List.length_append,List.length_cons,List.length_nil,controlSites,DerDigits.sites,List.length_map]
  omega

theorem applyDigits (l : Load .linuxRV) (b : Buffers) (s : Guest)
    (atChild : s.machine.regs.get? .PC = some b.digitsEntry)
    (loaded : Loaded l s) (p : DerDigits.Public) (observed : key l s = p) :
    ∃ t, Route engine .linuxRV b (children l) [.digits (trace p)] s.machine t ∧
      t.regs.get? .PC = some (DerDigits.callReturn l) ∧ t.regs.get? .x10 = some 0 ∧
      ProtectedFrame s.footprint s.machine t ∧
      t.mem = (patchWord s.machine (s.physicalAt s.output) (DerDigits.reference p.bytes).2).mem := by
  subst p
  obtain ⟨guest,run,post⟩ := modelExec loaded
  obtain ⟨⟨t,rfl,exec,pc⟩,first⟩ := run
  refine ⟨t,.call .digits atChild ⟨_,exec,pc,first⟩
    ⟨s,_,rfl,rfl,loaded,⟨⟨t,rfl,exec,pc⟩,first⟩,linux_equal⟩ ?_,pc,post⟩
  intro u other
  obtain ⟨es,steps,ret,early⟩ := other
  exact (exec.unique steps pc ret first early).2

end Quic.DerTime.RISCV64
