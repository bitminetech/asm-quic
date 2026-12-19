import Proofs.QuicCryptoOutRISCV64WriteByte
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
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Loop (a : Invocation) (s : RAMMachine) (pc i : Nat) : Prop where
  base : Base a s pc
  good : a.x.Proceed
  data : Mirror a.b.extent (view (bytes a s) a.b.state) (copied a.x i)
  slot : HasWord s 19 (a.b.state + BitVec.ofNat 64 a.x.request.slot)
  msg : HasWord s 20 (a.b.msg)
  count : HasWord s 21 (BitVec.ofNat 64 a.x.request.count)
  dest : HasWord s 5 (buffer a.b a.x)
  total : HasWord s 6 (BitVec.ofNat 64 (a.x.queued + a.x.request.count))
  index : HasWord s 7 (BitVec.ofNat 64 i)

def startCopyLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 142, 4, [(.read, p.state + BitVec.ofNat 64 slot,8)]⟩,
   ⟨p.entry + 146, 2, []⟩,
   ⟨p.entry + 148, 4, [(.read, p.state + BitVec.ofNat 64 slot+8,8)]⟩,
   ⟨p.entry + 152, 4, []⟩,
   ⟨p.entry + 154, 2, []⟩,
   ⟨p.entry + 156, 4, []⟩]

theorem startCopyScope (e : Loaded load a) :
    Scoped .linuxRV a.b (startCopyLog a.b a.x.request.slot) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 222 := rfl
  obtain ⟨f,q,_⟩ := e.input.slots g
  refine Scoped.cons (g.observed (d := 142) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.slot,8) from (.inr (.inr (.inl f.hit)))))) ?_
  refine Scoped.cons (g.observed (d := 146) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, a.b.state + BitVec.ofNat 64 a.x.request.slot+8,8) from (.inr (.inr (.inl q.hit)))))) ?_
  refine Scoped.cons (g.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 154) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem startCopy (e : Loaded load a) (d : Recorded a s) :
    ∃ z, Runs a (startCopyLog a.b a.x.request.slot) s z ∧ Loop a z 158 0 := by
  have h := d.held
  have c := d.base
  have p := c.here
  obtain ⟨f,q⟩ := e.input.recordedWords e.geometry d.good d.data
  have ready : Mirror a.b.extent (view (bytes a s) a.b.state) (copied a.x 0) := by
    rw [copiedZero];exact d.data
  have p52 := p
  rw [e.caller] at p52
  have x52 : HasWord s 19 (a.b.state + BitVec.ofNat 64 a.x.request.slot) := h.slot
  have val52 : mappedBytes (mapping a s) (a.b.state + BitVec.ofNat 64 a.x.request.slot) 8 = (BitVec.ofNat 64 a.x.destination) :=
    (mappedWord (m := bytes a s) f.fit rfl).trans f.value
  obtain ⟨r52,p53⟩ := one_load8 e p52 (by decide) (src := 19) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x52 0 rfl
    (a.b.state + BitVec.ofNat 64 a.x.request.slot) (BitVec.add_zero _) ⟨by decide,f.align,f.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val52] at r52 p53
  have see52 : reg s .x19 = a.b.state + BitVec.ofNat 64 a.x.request.slot := by
    have val : s.regs.get? .x19 = some (a.b.state + BitVec.ofNat 64 a.x.request.slot) := x52
    simp [reg,val]
  let u53 := regStep load.actualEntry 142 s 5 (BitVec.ofNat 64 a.x.destination)
  change At (a := a) load u53 146 at p53
  have lhs53 : HasWord u53 5 (BitVec.ofNat 64 a.x.destination) := word_set (n := 5) (validReg _ (by decide)) _
  have rhs53 : HasWord u53 9 (a.b.state) := (h.state).regKeep (by decide)
  obtain ⟨r53,p54⟩ := one_add e p53 (by decide) (lhs := 5) (rhs := 9) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs53 rhs53 rfl
  let u54 := regStep load.actualEntry 146 u53 5 (BitVec.ofNat 64 a.x.destination + a.b.state)
  change At (a := a) load u54 148 at p54
  have x54 : HasWord u54 19 (a.b.state + BitVec.ofNat 64 a.x.request.slot) := ((h.slot).regKeep (by decide)).regKeep (by decide)
  have val54 : mappedBytes (mapping a u54) (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) 8 = (BitVec.ofNat 64 a.x.queued) :=
    (mappedWord (m := bytes a s) q.fit rfl).trans q.value
  obtain ⟨r54,p55⟩ := one_load8 e p54 (by decide) (src := 19) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x54 8 rfl
    (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) rfl ⟨by decide,q.align,q.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val54] at r54 p55
  have see54 : reg u54 .x19 = a.b.state + BitVec.ofNat 64 a.x.request.slot := by
    have val : u54.regs.get? .x19 = some (a.b.state + BitVec.ofNat 64 a.x.request.slot) := x54
    simp [reg,val]
  let u55 := regStep load.actualEntry 148 u54 6 (BitVec.ofNat 64 a.x.queued)
  change At (a := a) load u55 152 at p55
  have lhs55 : HasWord u55 5 (BitVec.ofNat 64 a.x.destination + a.b.state) := (word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs55 : HasWord u55 6 (BitVec.ofNat 64 a.x.queued) := word_set (n := 6) (validReg _ (by decide)) _
  obtain ⟨r55,p56⟩ := one_add e p55 (by decide) (lhs := 5) (rhs := 6) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs55 rhs55 rfl
  let u56 := regStep load.actualEntry 152 u55 5 (BitVec.ofNat 64 a.x.destination + a.b.state + BitVec.ofNat 64 a.x.queued)
  change At (a := a) load u56 154 at p56
  have lhs56 : HasWord u56 6 (BitVec.ofNat 64 a.x.queued) := (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs56 : HasWord u56 21 (BitVec.ofNat 64 a.x.request.count) := ((((h.count).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r56,p57⟩ := one_add e p56 (by decide) (lhs := 6) (rhs := 21) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs56 rhs56 rfl
  let u57 := regStep load.actualEntry 154 u56 6 (BitVec.ofNat 64 a.x.queued + BitVec.ofNat 64 a.x.request.count)
  change At (a := a) load u57 156 at p57
  obtain ⟨r57,p58⟩ := one_addi e p57 (by decide) (src := 0) (dst := 7) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u58 := regStep load.actualEntry 156 u57 7 0
  have run := r52.append (r53.append (r54.append (r55.append (r56.append (r57)))))
  simp only [observe,e.width,List.cons_append,List.nil_append,see52,see54] at run
  refine ⟨u58,?_,⟨?_,((((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),c.bank,c.framed.mem p58.frame rfl⟩,d.good,ready,
    ((((((h.slot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),((((((h.msg).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),((((((h.count).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),?_,?_,word_set (validReg _ (by decide)) _⟩
  · unfold startCopyLog;rw [e.entry];exact run
  · rw [e.caller];exact p58
  · unfold buffer
    rw [BitVec.add_comm a.b.state]
    exact ((word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  · rw [BitVec.ofNat_add]
    exact (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)

end Quic.CryptoOut.RISCV64
