import Proofs.QuicHpCoreRISCV64Bind

noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}
open Quic.HpMask (zeroInput)
open Crypto.HMACSHA256 (EncodedByteList)

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Native (Match)
attribute [local irreducible] Arm64.Memory.read64


abbrev keyBytes (p : Placement) (s : Machine) := read16 (view p s).byteAt (key s)
abbrev sampleBytes (p : Placement) (s : Machine) := read16 (view p s).byteAt (sample s)

theorem Issued.ready (h : Issued p base s t) (e : Entry p base s perm) (g : Grants p base s perm) :
    ∃ c : WrapperInvocation (childPC base), c.cpu = cpu p base t perm ∧
      c.input = zeroInput ∧ c.capacity = 40 ∧
      c.key = keyBytes p s ∧ c.counter = sampleBytes p s := by
  let d := cpu p base t perm
  have a := h.args (perm:=perm)
  obtain ⟨enc,cap,k,b⟩ := h.inputs e d.mem h.memWord (fun _ => rfl)
  obtain ⟨regions,exe,rights⟩ := g.access t h.frame a.sp a.keyAt a.sampleAt a.input a.output a.start a.count a.capacity
  have link : (d.reg 1#5).toNat % 2 = 0 := by
    unfold d
    rw [a.ret]
    have := e.aligned
    simp [offset,BitVec.toNat_add];omega
  have pc : d.pc = wrapperPC (childPC base) 0 := (BitVec.add_zero _).symm
  have input : EncodedByteList d.mem (d.reg 12#5) zeroInput := by
    unfold d;rw [a.input];exact enc
  have keyAt (i : Fin 16) : d.mem.read8 (atByte (d.reg 10#5) i.val) = (keyBytes p s)[i].toBitVec := by
    change _ = (keyBytes p s)[i.val].toBitVec
    unfold d
    rw [a.keyAt,keyBytes,read16,Vector.getElem_ofFn]
    exact k i
  let c : WrapperInvocation (childPC base) :=
    ⟨d,keyBytes p s,zeroInput,40,40,regions,zeroInput_layout,by decide,input,keyAt,pc,
      childAligned e,link,(h.loaded g).code,exe,h.table g,rights⟩
  refine ⟨c,rfl,rfl,?_,rfl,?_⟩
  · change (wrapperOutputCapacity (cpu p base t perm)).toNat = 40
    rw [a.capacity];rfl
  · change read16 d.mem.read8 (d.reg 11#5) = _
    unfold d
    rw [a.sampleAt]
    apply Vector.ext
    intro i hi
    simp only [sampleBytes,read16,Vector.getElem_ofFn]
    exact congrArg UInt8.ofBitVec (b ⟨i,hi⟩)

theorem Arguments.public {d f : CPU} (h : Arguments base s d) (j : Arguments base u f)
    (pc : d.pc = f.pc) (same : Public s u) : WrapperPublic d f := by
  have sp : stack s = stack u := by unfold stack; rw [same.1]
  have slotEq (i : Nat) : slot s i = slot u i := by unfold slot;rw [sp]
  refine ⟨⟨pc,?_⟩,h.capacity.trans j.capacity.symm,h.count.trans j.count.symm,h.start.trans j.start.symm⟩
  intro r hr
  simp only [wrapperPublicRegisters,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact h.sp.trans (sp.trans j.sp.symm)
  · exact h.keyAt.trans (same.2.1.trans j.keyAt.symm)
  · exact h.sampleAt.trans ((slotEq _).trans j.sampleAt.symm)
  · exact h.input.trans ((slotEq _).trans j.input.symm)
  · exact h.output.trans ((slotEq _).trans j.output.symm)

#print axioms Issued.ready
#print axioms Arguments.public

end Quic.HpCore.RISCV64
