import Proofs.QuicConnFindODCIDRVTests

noncomputable section
namespace Quic.ConnFindODCID.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable {l : Load .linuxRV} {x : Invocation} {e : Entry l x} {s t : RAMMachine} {off : Nat}

variable {i n : Nat}

theorem miss (h : Ready e 208 s) (f : Safe x s) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(208,4)] []) t ∧ Publish e 0 t := by
  obtain ⟨path,next⟩ := step208 h
  refine ⟨_,path,next,⟨f.mem,?_⟩,?_⟩ <;>
    simp (config := {decide := true}) only [advance,stage,read_put,read_put_other,f.output]

theorem exitEmpty (ok : Cursor e i 0 s) :
    ∃ t, Prefix (l.actualCall+4) s (emptyTrace .linuxRV l.actualEntry) t ∧ Publish e 0 t := by
  obtain ⟨h,f⟩ := ok
  obtain ⟨a,path,next,same⟩ := edge48 h (a := 0) f.count
  rw [if_pos rfl] at next
  obtain ⟨t,tail,res⟩ := miss next (f.keep same).toSafe
  exact ⟨t,path.append tail,res⟩

theorem enterLoop (ok : Cursor e i (n+1) s) (limit : n+1 < 65536) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(48,4)] []) t ∧
      Ready e 52 t ∧ Inv x i (n+1) t := by
  obtain ⟨h,f⟩ := ok
  obtain ⟨t,path,next,same⟩ := edge48 h f.count
  have nz : BitVec.ofNat 64 (n+1) ≠ 0 := by
    intro eq
    have z := congrArg BitVec.toNat eq
    change (n+1) % 2^64 = 0 at z
    omega
  rw [if_neg nz] at next
  exact ⟨t,path,next,f.keep same⟩

theorem foundSlot (h : Ready e 180 s) (f : Inv x i n s) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(180,4),(184,4)] []) t ∧
      Publish e (BitVec.ofNat 64 (ConnAt.slotOffset ConnAt.tableOffset i)) t := by
  obtain ⟨a,ha⟩ := step180 h f.slot f.node
  obtain ⟨t,b,hb,same⟩ := edge184 ha
  refine ⟨t,a.append b,hb,⟨same.1.symm.trans f.mem,?_⟩,?_⟩ <;>
    apply same.reg (by decide) (by decide) <;>
    simp (config := {decide := true}) only [advance,stage,read_put,read_put_other,f.output,offsetFromBase]

theorem bump (h : Ready e 188 s) (f : Inv x i (n+1) s) :
    ∃ t, Prefix (l.actualCall+4) s (emit l.actualEntry [(188,4),(192,4),(196,4)] []) t ∧
      Cursor e (i+1) n t := by
  obtain ⟨a,ha⟩ := step188 h f.slot f.stride
  obtain ⟨b,hb⟩ := step192 ha (a := BitVec.ofNat 64 (n+1))
    (by simp (config := {decide := true}) only [advance,stage,read_put_other,f.count])
  obtain ⟨t,c,hc,same⟩ := edge196 hb
  have dec : BitVec.ofNat 64 (n+1) + (4095#12).signExtend 64 = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add,BitVec.add_assoc]; exact BitVec.add_zero _
  refine ⟨t,a.append (b.append c),hc,Inv.keep ?_ same⟩
  refine ⟨⟨f.mem,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (config := {decide := true}) only [advance,stage,read_put,read_put_other,
      f.output,f.cid,f.socket,f.address,f.node,f.length,f.stride,dec,nextSlot]

end Quic.ConnFindODCID.RISCV64
