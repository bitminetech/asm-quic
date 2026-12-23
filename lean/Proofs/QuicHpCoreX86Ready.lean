import Proofs.QuicHpCoreX86Child
import Proofs.QuicHpCoreX86Layout

namespace Quic.HpCore.X86_64
open X86 Crypto.X86_64
open Quic.HpMask (zeroInput)
open Crypto.AES128CTR.X86_64
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Baseline (Authority)

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
variable {os : OS} {base : Val} {s t u v : Cpu} {a : Authority}

structure Grants (os : OS) (base : Val) (s : Cpu) (a : Authority) : Prop where
  address : canonical (childPC os base) = true
  image : canonicalSpan (childPC os base) (literalsOffset + literals.size)
  code : CtrCodeLoaded (childPC os base) s
  codeRights : CtrCodeAuthority (childPC os base) a
  immutable : ∀ p, codeBytes (childPC os base) p → stackFree s p
  literals : CtrLiteralsLoaded (childPC os base) s.mem
  table : ∀ i : Fin Crypto.AES128CTR.X86_64.literals.size, stackFree s
    ((literalRegion (childPC os base)).base + BitVec.ofNat 64 i.val)
  access : ∀ c : Cpu, c.regs.rsp = spot s 1424 → c.regs.rdi = s.regs.rdi →
    c.regs.rsi = staging s+112 → c.regs.rdx = staging s+32 → c.regs.rcx = staging s+72 →
    c.mem.readSize .q (c.regs.rdx+8) = 24 → wrapperInputCount c = 16 → wrapperOutputCapacity c = 40 →
    WrapperCallRegions (childPC os base) a c 40 40 ∧ ScopedAuthority (wrapperScope (childPC os base) c 40 40) a

structure Headers (t : Cpu) : Prop where
  offset : t.mem.readSize .q (t.regs.rdx+8) = 24
  count : wrapperInputCount t = 16
  capacity : wrapperOutputCapacity t = 40

theorem Issued.headers (h : Issued os base s t) : Headers t :=
  ⟨(byteView_read64 _ _).trans h.layout.start,(byteView_read64 _ _).trans h.layout.count,
    (byteView_read64 _ _).trans h.layout.capacity⟩

theorem Issued.ready (h : Issued os base s t) (e : Entry os base s) (g : Grants os base s a) :
    ∃ c : WrapperInvocation (childPC os base), c.cpu = t ∧ c.authority = a ∧
      c.input = zeroInput ∧ c.capacity = 40 ∧
      c.key = read16 s.mem.read s.regs.rdi ∧ c.counter = read16 s.mem.read s.regs.rsi := by
  obtain ⟨enc,cap,key,sample⟩ := h.inputs e
  obtain ⟨regions,rights⟩ := g.access t h.sp h.key h.sample h.input h.output h.headers.offset h.headers.count h.headers.capacity
  have loaded : CtrCodeLoaded (childPC os base) t := by
    intro r i hi
    exact (congrArg UInt8.ofBitVec (h.fixed.same _ (g.immutable _ ⟨r,i,hi,rfl⟩))).trans (g.code r i hi)
  have table : CtrLiteralsLoaded (childPC os base) t.mem := fun i =>
    (h.fixed.same _ (g.table i)).trans (g.literals i)
  have link : canonical (t.mem.readSize .q t.regs.rsp) = true := by
    rw [h.ret]
    exact e.codeValid 112 (by decide)
  have pc : t.rip = wrapperPC (childPC os base) 0 := by
    rw [h.pc];exact (BitVec.add_zero _).symm
  let c : WrapperInvocation (childPC os base) :=
    ⟨t,a,read16 s.mem.read s.regs.rdi,zeroInput,40,40,regions,zeroInput_layout,by decide,
      enc,by intro i; change _ = (read16 s.mem.read s.regs.rdi)[i.val].toBitVec; rw [read16,Vector.getElem_ofFn]; exact key i,
      pc,h.live,link,g.image,loaded,g.codeRights,table,rights⟩
  refine ⟨c,rfl,rfl,rfl,?_,rfl,?_⟩
  · change (wrapperOutputCapacity t).toNat = 40
    rw [h.headers.capacity];rfl
  · change read16 t.mem.read t.regs.rsi = _
    apply Vector.ext
    intro i hi
    simp only [read16,Vector.getElem_ofFn]
    exact congrArg UInt8.ofBitVec (sample ⟨i,hi⟩)

theorem Issued.public (h : Issued os base s t) (j : Issued os base u v) (same : Public s u) :
    WrapperPublic t v := by
  have sp : staging s = staging u := by unfold staging; rw [same.1]
  have slot : spot s 1424 = spot u 1424 := by unfold spot bottom; rw [same.1]
  refine ⟨⟨h.pc.trans j.pc.symm,?_⟩,h.headers.capacity.trans j.headers.capacity.symm,
    h.headers.count.trans j.headers.count.symm,h.headers.offset.trans j.headers.offset.symm⟩
  intro r hr
  simp [wrapperPublicRegisters] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact h.sp.trans (slot.trans j.sp.symm)
  · exact h.key.trans (same.2.1.trans j.key.symm)
  · exact h.sample.trans ((congrArg (· + 112) sp).trans j.sample.symm)
  · exact h.input.trans ((congrArg (· + 32) sp).trans j.input.symm)
  · exact h.output.trans ((congrArg (· + 72) sp).trans j.output.symm)

#print axioms Issued.ready
#print axioms Issued.public

end Quic.HpCore.X86_64
