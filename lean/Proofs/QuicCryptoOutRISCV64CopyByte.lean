import Proofs.QuicCryptoOutRISCV64CopyTest
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 950000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def copyByteLog (p : Buffers) (x : Input) (i : Nat) : List Event :=
  [⟨p.entry + 162, 4, []⟩,
   ⟨p.entry + 166, 4, [(.read, cursor p.msg i,1)]⟩,
   ⟨p.entry + 170, 4, []⟩,
   ⟨p.entry + 174, 4, [(.write, cursor (buffer p x) i,1)]⟩,
   ⟨p.entry + 178, 2, []⟩,
   ⟨p.entry + 180, 4, []⟩]

theorem copyByteScope (e : Loaded load a) (go : a.x.Proceed) {i : Nat} (hi : i < a.x.request.count) :
    Scoped .linuxRV a.b (copyByteLog a.b a.x i) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  have w := e.input.window go
  refine Scoped.cons (g.observed (d := 162) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 166) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, cursor a.b.msg i,1) from (.inr (.inl (w.sourceAt g hi).1))))) ?_
  refine Scoped.cons (g.observed (d := 170) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 174) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, cursor (buffer a.b a.x) i,1) from (.inl (w.byte g hi).1)))) ?_
  refine Scoped.cons (g.observed (d := 178) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem copyByte (e : Loaded load a) {i : Nat} (c : Loop a s 162 i)
    (hi : i < a.x.request.count) :
    ∃ z, Runs a (copyByteLog a.b a.x i) s z ∧ Loop a z 158 (i+1) := by
  have g := e.geometry
  have w := e.input.window c.good
  have src := (w.sourceAt g hi).1
  have hit := w.hit g hi
  have h := c.base
  have p := h.here
  have val := e.input.sourceByte g c.good hi h.framed.2
  have p59 := p
  rw [e.caller] at p59
  have lhs59 : HasWord s 20 (a.b.msg) := c.msg
  have rhs59 : HasWord s 7 (BitVec.ofNat 64 i) := c.index
  obtain ⟨r59,p60⟩ := one_add e p59 (by decide) (lhs := 20) (rhs := 7) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs59 rhs59 rfl
  let u60 := regStep load.actualEntry 162 s 28 (a.b.msg + BitVec.ofNat 64 i)
  change At (a := a) load u60 166 at p60
  have ptr : HasWord u60 28 (cursor a.b.msg i) := word_set (n := 28) (validReg _ (by decide)) _
  have see : reg u60 .x28 = cursor a.b.msg i := by
    have eq : u60.regs.get? .x28 = some (cursor a.b.msg i) := ptr
    simp [reg,eq]
  have value : mappedBytes (mapping a u60) (cursor a.b.msg i) 1 = (a.x.msg i).toBitVec := by
    rw [←val,tlsByte];rfl
  obtain ⟨r60,p61⟩ := one_load1 e p60 (by decide) (src := 28) (dst := 29)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 0 rfl _ (BitVec.add_zero _)
    ⟨.inl rfl,Nat.mod_one _,.inr (.inl src)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r60 p61
  let u61 := regStep load.actualEntry 166 u60 29 ((a.x.msg i).toBitVec.zeroExtend 64)
  change At (a := a) load u61 170 at p61
  have lhs61 : HasWord u61 5 (buffer a.b a.x) := ((c.dest).regKeep (by decide)).regKeep (by decide)
  have rhs61 : HasWord u61 7 (BitVec.ofNat 64 i) := ((c.index).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r61,p62⟩ := one_add e p61 (by decide) (lhs := 5) (rhs := 7) (dst := 28)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs61 rhs61 rfl
  let u62 := regStep load.actualEntry 170 u61 28 (buffer a.b a.x + BitVec.ofNat 64 i)
  change At (a := a) load u62 174 at p62
  have to : HasWord u62 28 (cursor (buffer a.b a.x) i) := word_set (n := 28) (validReg _ (by decide)) _
  have seeTo : reg u62 .x28 = cursor (buffer a.b a.x) i := by
    have eq : u62.regs.get? .x28 = some (cursor (buffer a.b a.x) i) := to
    simp [reg,eq]
  have payload : HasWord u62 29 ((a.x.msg i).toBitVec.zeroExtend 64) := (word_set (n := 29) (validReg _ (by decide)) _).regKeep (by decide)
  obtain ⟨r62,p63⟩ := one_store1 e p62 (by decide) (base := 28) (src := 29)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ to payload 0 rfl (BitVec.add_zero _)
    (tlsWrite a _ hit) (Nat.mod_one _)
  have trim : ((a.x.msg i).toBitVec.zeroExtend 64).setWidth (8*1) = (a.x.msg i).toBitVec := by simp
  rw [trim] at r62 p63
  let u63 := storeStep load.actualEntry 174 u62 (a.physical (cursor (buffer a.b a.x) i)) 1 (a.x.msg i).toBitVec
  change At (a := a) load u63 178 at p63
  have step : HasWord u63 7 (BitVec.ofNat 64 i) := ((((c.index).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep
  obtain ⟨r63,p64⟩ := one_addi e p63 (by decide) (src := 7) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ step 1 rfl
  let u64 := regStep load.actualEntry 178 u63 7 (BitVec.ofNat 64 (i+1))
  have next : BitVec.ofNat 64 i + sign_extend (m := 64) (1 : BitVec 12) = BitVec.ofNat 64 (i+1) :=
    (BitVec.ofNat_add i 1).symm
  rw [next] at p64 r63
  change At (a := a) load u64 180 at p64
  obtain ⟨r64,p65⟩ := one_jal e p64 (by decide) (dest := 158) (-22) rfl (pc_relative _ _ rfl) rfl
  let z := jumpStep load.actualEntry 180 u64 (address load.actualEntry 158)
  have run := r59.append (r60.append (r61.append (r62.append (r63.append (r64)))))
  simp only [observe,e.width,List.cons_append,List.nil_append,see,seeTo] at run
  have byte : ByteWrite (bytes a s) (bytes a z) (cursor (buffer a.b a.x) i) (a.x.msg i) :=
    byteWrite e (stage load.actualEntry 174 u62) hit (a.x.msg i).toBitVec
  have same := byte.bank hit g
  have bank := h.bank.keep (m := bytes a z) (fun j hj => same _ (save_cell e j hj).read)
  have fr : Framed a z := ⟨p65.frame,fun v away =>
    (byte.away hit away.1).trans (h.framed.2 v away)⟩
  refine ⟨z,?_,⟨?_,?_,bank,fr⟩,c.good,w.store g hi c.data byte,?_,?_,?_,?_,?_,?_⟩
  · unfold copyByteLog;rw [e.entry];exact run
  · rw [e.caller];exact p65
  · exact (((((h.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).jump
  · exact (((((c.slot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).jump
  · exact (((((c.msg).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).jump
  · exact (((((c.count).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).jump
  · exact (((((c.dest).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).jump
  · exact (((((c.total).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)).jump
  · exact (word_set (n := 7) (validReg _ (by decide)) _).jump

end Quic.CryptoOut.RISCV64
