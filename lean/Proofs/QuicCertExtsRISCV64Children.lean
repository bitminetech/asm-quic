import Proofs.QuicDerNextRISCV64Aligned
import Proofs.QuicExtUnderstoodRISCV64
import Proofs.QuicCertExtsBinding
import Expected.QuicCertExtsRISCV64Children

noncomputable section
namespace Quic.CertExts.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered

def derTrace (k : DerNext.Public) : List DerNext.Access :=
  DerNext.alignedHead .linuxRV k ++
    Quic.DerNext.RISCV64.trace (DerNext.suffixKey .linuxRV k)

theorem derLength (k : DerNext.Public) : (derTrace k).length ≤ 46 := by
  unfold derTrace Quic.DerNext.RISCV64.trace
  rw [List.length_append,DerNext.alignedHead,List.length_map,List.length_map]
  generalize DerNext.route _ = row
  cases row <;> first | decide | rename_i flag; cases flag <;> decide

theorem policyLength (k : ExtUnderstood.Public) : (Quic.ExtUnderstood.RISCV64.trace k).length ≤ 40 := by
  unfold Quic.ExtUnderstood.RISCV64.trace
  rw [List.length_map]
  cases ExtUnderstood.route k.bytes <;> decide

open Quic.RISCV64.WordRAM

theorem applyDer {l : Load .linuxRV} {d : Calls .linuxRV} {b : Buffers}
    (r : Resolved l d b) (j : Site) (s : Quic.DerNext.RISCV64.Guest)
    (atEntry : s.machine.regs.get? .PC = some b.derEntry)
    (resume : s.machine.regs.get? .x1 = some (DerNext.callReturn (d.der j)))
    (loaded : Quic.DerNext.RISCV64.AlignedLoaded (d.der j) s) (k : DerNext.Public)
    (keyEq : Quic.DerNext.RISCV64.alignedKey (d.der j) s = k) :
    ∃ t, Route engine .linuxRV b (children d) [.der (derTrace k)] s.machine t ∧
      t.regs.get? .PC = some (DerNext.callReturn (d.der j)) ∧
      t.regs.get? .x10 = some (DerNext.results k).1 ∧
      ProtectedFrame s.footprint s.machine t ∧ t.mem = Quic.DerNext.RISCV64.specMemory k s := by
  subst k
  obtain ⟨t,run,post⟩ := Quic.DerNext.RISCV64.alignedExec loaded
  have witness := run
  obtain ⟨⟨m,shape,body,pc⟩,early⟩ := run
  have eq : t = m := congrArg Quic.DerNext.RISCV64.Guest.machine shape
  subst m
  refine ⟨t,.call .der atEntry ⟨j,_,resume,body,pc,early⟩
    ⟨j,s,_,rfl,rfl,loaded,witness,Quic.DerNext.RISCV64.linux_aligned_equal⟩ ?_,post⟩
  intro u other
  obtain ⟨i,es,link,second,stop,before⟩ := other
  have same : i = j := Buffers.different .linuxRV b
    ((r.resume i).symm.trans ((Option.some.inj (link.symm.trans resume)).trans (r.resume j)))
  subst i
  exact (body.unique second pc stop early before).2

theorem applyPolicy (d : Calls .linuxRV) (b : Buffers) (s : Quic.ExtUnderstood.RISCV64.Guest)
    (atEntry : s.machine.regs.get? .PC = some b.policyEntry)
    (loaded : Quic.ExtUnderstood.RISCV64.Loaded d.policy s) (k : ExtUnderstood.Public)
    (keyEq : Quic.ExtUnderstood.RISCV64.key d.policy s = k) :
    ∃ t, Route engine .linuxRV b (children d)
      [.policy (Quic.ExtUnderstood.RISCV64.trace k)] s.machine t ∧
      t.regs.get? .PC = some (ExtUnderstood.callReturn d.policy) ∧
      t.regs.get? .x10 = some 0 ∧ ProtectedFrame s.footprint s.machine t ∧
      t.mem = (patchWord s.machine (s.physicalAt s.output) (ExtUnderstood.reference k.bytes).2).mem := by
  subst k
  obtain ⟨t,run,post⟩ := Quic.ExtUnderstood.RISCV64.modelExec loaded
  have witness := run
  obtain ⟨⟨m,shape,body,pc⟩,early⟩ := run
  subst t
  refine ⟨m,.call .policy atEntry ⟨_,body,pc,early⟩
    ⟨s,_,rfl,rfl,loaded,witness,Quic.ExtUnderstood.RISCV64.linux_equal⟩ ?_,pc,post⟩
  intro u other
  obtain ⟨es,second,stop,before⟩ := other
  exact (body.unique second pc stop early before).2

end Quic.CertExts.RISCV64
