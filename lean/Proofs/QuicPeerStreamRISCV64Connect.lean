import Proofs.QuicPeerStreamRISCV64Holding

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def connectLog (p : Buffers) : List Event :=
  [⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 30, 2, []⟩,
   ⟨p.entry + 32, 4, [(.read,p.request,8)]⟩,
   ⟨p.entry + 36, 4, [(.read,p.request+8,8)]⟩,
   ⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 44, 4, [(.write,p.localBase .linuxRV,8)]⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 13 28) :
    ∃ t, Runs a (connectLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 46) ∧
      HasWord t 10 (a.b.state) ∧ HasWord t 11 (a.b.request) ∧
      HasWord t 18 (BitVec.ofNat 64 a.input.id.val) := by
  obtain ⟨view,spill⟩ := c.saving.done
  obtain ⟨first,second,at8⟩ := e.geometry.requestWords
  have fit0 := subvalid e.geometry.event first
  have fit8 := subvalid e.geometry.event second
  have cell := e.geometry.locals
  have state : HasWord s 10 (a.b.state) := by
    change s.regs.get? .x10 = some a.b.state
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact e.state
  have request : HasWord s 11 (a.b.request) := by
    change s.regs.get? .x11 = some a.b.request
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact e.request
  have output : HasWord s 12 (a.b.output) := by
    change s.regs.get? .x12 = some a.b.output
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact e.output
  have p14 : At (a := a) load s 28 := ⟨by rw [← e.entry]; exact c.pc,c.frame.1⟩
  have r14 := one_add e p14 (by decide) (lhs := 0) (rhs := 10) (dst := 22)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl state rfl
  dsimp only at r14
  rw [BitVec.zero_add] at r14
  let u15 := regStep load.actualEntry 28 s 22 (a.b.state)
  have p15 : At (a := a) load u15 30 := r14.2
  have v15 : HasWord u15 22 (a.b.state) := word_set (validReg _ (by decide)) _
  have r15 := one_add e p15 (by decide) (lhs := 0) (rhs := 12) (dst := 21)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl (output.regKeep (by decide)) rfl
  dsimp only at r15
  rw [BitVec.zero_add] at r15
  let u16 := regStep load.actualEntry 30 u15 21 (a.b.output)
  have p16 : At (a := a) load u16 32 := r15.2
  have v16 : HasWord u16 21 (a.b.output) := word_set (validReg _ (by decide)) _
  have aligned : (a.b.request+8).toNat % 8 = 0 := by
    rw [at8]; have := e.geometry.requestAlign; omega
  have r16 := one_load8 e p16 (by decide) (src := 11) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ((request.regKeep (by decide)).regKeep (by decide)) 0 rfl (a.b.request) (by change a.b.request+0 = _; bv_omega)
    ⟨.inr (.inr rfl),e.geometry.requestAlign,.inl first⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r16
  rw [mappedWord (a := a) (s := u16) fit0 (show bytes a u16 = bytes a s from rfl),
    view.owner e.geometry a.input] at r16
  let u17 := regStep load.actualEntry 32 u16 5 (BitVec.ofNat 64 a.input.layout.base.conn)
  have p17 : At (a := a) load u17 36 := r16.2
  have v17 : HasWord u17 5 (BitVec.ofNat 64 a.input.layout.base.conn) := word_set (validReg _ (by decide)) _
  have r17 := one_load8 e p17 (by decide) (src := 11) (dst := 18)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ (((request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 8 rfl (a.b.request+8) rfl
    ⟨.inr (.inr rfl),aligned,.inl second⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r17
  rw [mappedWord (a := a) (s := u17) fit8 (show bytes a u17 = bytes a s from rfl),
    view.query e.geometry a.input] at r17
  let u18 := regStep load.actualEntry 36 u17 18 (BitVec.ofNat 64 a.input.id.val)
  have p18 : At (a := a) load u18 40 := r17.2
  have v18 : HasWord u18 18 (BitVec.ofNat 64 a.input.id.val) := word_set (validReg _ (by decide)) _
  have r18 := one_add e p18 (by decide) (lhs := 22) (rhs := 5) (dst := 9)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (((v15.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (v17.regKeep (by decide)) rfl
  let u19 := regStep load.actualEntry 40 u18 9 (a.b.state + BitVec.ofNat 64 a.input.layout.base.conn)
  have p19 : At (a := a) load u19 44 := r18.2
  have v19 : HasWord u19 9 (a.b.state + BitVec.ofNat 64 a.input.layout.base.conn) := word_set (validReg _ (by decide)) _
  have allow : canWrite (buffers a) ((buffers a).localBase .linuxRV) 8 :=
    ⟨.inr (.inr rfl),cell.2.2,.inr (.inr cell.1)⟩
  have r19 := one_store8 e p19 (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ (((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) ((v17.regKeep (by decide)).regKeep (by decide)) 112 rfl (local_address a) allow cell.2.2
  let u20 := storeStep load.actualEntry 44 u19 (a.physical ((buffers a).localBase .linuxRV)) 8 ((BitVec.ofNat 64 a.input.layout.base.conn).setWidth (8*8))
  have p20 : At (a := a) load u20 46 := r19.2
  obtain ⟨frame,mem⟩ := store_at e (c.frame.mem p19.frame rfl) p20.frame (off := 44) (w := BitVec.ofNat 64 a.input.layout.base.conn) allow rfl
  have view' := view.stack e.geometry (Geometry.inStack cell.1) (BitVec.ofNat 64 a.input.layout.base.conn)
  have spill' := protect_saved e spill (BitVec.ofNat 64 a.input.layout.base.conn)
  have owner := wordWritten (bytes a s) ((buffers a).localBase .linuxRV) (BitVec.ofNat 64 a.input.layout.base.conn)
  change bytes a u20 = written (bytes a s) _ _ at mem
  rw [← mem] at view' spill' owner
  refine ⟨u20,?_,⟨frame,view',spill',(((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,
    ((((v15.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,(((v16.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,v19.storeKeep,owner⟩,?_,
    (((((state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,(((((request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,(v18.regKeep (by decide)).storeKeep⟩
  · have run := (((((r14.1.append r15.1).append r16.1).append r17.1).append r18.1).append r19.1)
    have h16 : HasWord u16 11 a.b.request := ((request.regKeep (by decide)).regKeep (by decide))
    have h17 : HasWord u17 11 a.b.request := (((request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
    have h19 : HasWord u19 2 (frameBase a.b) := (((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
    change u16.regs.get? .x11 = some _ at h16
    change u17.regs.get? .x11 = some _ at h17
    have a16 : reg u16 .x11 = a.b.request := by simp [reg,h16]; rfl
    have a17 : reg u17 .x11 = a.b.request := by simp [reg,h17]; rfl
    simp only [observe,e.width,List.cons_append,List.nil_append,reg2 h19,local_address a,a16,a17] at run
    unfold connectLog
    rw [e.entry]
    exact run
  · rw [e.entry]; exact p20.pc

end Quic.PeerStream.RISCV64
