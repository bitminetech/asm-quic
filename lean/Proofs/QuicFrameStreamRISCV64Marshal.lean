import Proofs.QuicFrameStreamRISCV64Fill

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


structure Marshalled (a : Invocation) (h : Header) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  words : Records .linuxRV a.b (bytes a s) (argsWords a.input.q h)
  answer : decoded a.input = some h
  output : HasWord s 19 (a.b.output)
  arg : HasWord s 10 (a.b.state)
  req : HasWord s 11 (a.b.inner.request)
  payload : HasWord s 12 ((a.b.receiver h).data)
  dest : HasWord s 13 (a.b.output)
  next : HasWord s 21 (BitVec.ofNat 64 h.next)
  init : Initialized s

def marshalLog (p : Buffers) : List Event :=
  [⟨p.entry + 172, 4, []⟩,
   ⟨p.entry + 176, 4, []⟩,
   ⟨p.entry + 178, 2, []⟩,
   ⟨p.entry + 180, 4, []⟩,
   ⟨p.entry + 184, 4, []⟩]

theorem marshal (e : Loaded load a) {h : Header} (d : Filled a h s) (p60 : At (a := a) load s 172) :
    ∃ t, Runs a (marshalLog (buffers a)) s t ∧ Marshalled a h t ∧ At (a := a) load t 186 := by
  have c := d.base
  have bound := baseMask e.geometry d.answer
  have addr : a.b.inner.request = frameBase (buffers a) + 80 := by rw [e.geometry.receiverArgs,args_eq]
  obtain ⟨r60,p61⟩ := one_andi e p60 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ d.cursor (-8) rfl
  have eq : BitVec.ofNat 64 h.cursor &&& sign_extend (m := 64) (-8 : BitVec 12) =
      BitVec.ofNat 64 h.base := bound
  rw [eq] at r60 p61
  let u61 := regStep load.actualEntry 172 s 5 (BitVec.ofNat 64 h.base)
  change At (a := a) load u61 176 at p61
  have rhs61 : HasWord u61 9 (a.b.state) := d.state.regKeep (by decide)
  obtain ⟨r61,p62⟩ := one_add e p61 (by decide) (lhs := 0) (rhs := 9) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs61 rfl
  rw [show (0 : Address) + (a.b.state) = a.b.state from BitVec.zero_add _] at r61 p62
  let u62 := regStep load.actualEntry 176 u61 10 (a.b.state)
  change At (a := a) load u62 178 at p62
  have lhs62 : HasWord u62 2 (frameBase (buffers a)) := (c.sp.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r62,p63⟩ := one_addi e p62 (by decide) (src := 2) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs62 80 rfl
  let u63 := regStep load.actualEntry 178 u62 11 (frameBase (buffers a) + 80)
  change At (a := a) load u63 180 at p63
  have lhs63 : HasWord u63 18 (a.b.packet) := ((d.packet.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have rhs63 : HasWord u63 5 (BitVec.ofNat 64 h.base) := ((word_set (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r63,p64⟩ := one_add e p63 (by decide) (lhs := 18) (rhs := 5) (dst := 12)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs63 rhs63 rfl
  let u64 := regStep load.actualEntry 180 u63 12 (a.b.packet + BitVec.ofNat 64 h.base)
  change At (a := a) load u64 184 at p64
  have rhs64 : HasWord u64 19 (a.b.output) := (((d.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r64,p65⟩ := one_add e p64 (by decide) (lhs := 0) (rhs := 19) (dst := 13)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs64 rfl
  rw [show (0 : Address) + (a.b.output) = a.b.output from BitVec.zero_add _] at r64 p65
  let u65 := regStep load.actualEntry 184 u64 13 (a.b.output)
  change At (a := a) load u65 186 at p65
  have run := r60.append (r61.append (r62.append (r63.append (r64))))
  refine ⟨u65,?_,⟨⟨c.frame.mem p65.frame rfl,c.view,c.spill,(((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)⟩,d.words,d.answer,
    (((((d.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),?_,(word_set (n := 12) (validReg _ (by decide)) _).regKeep (by decide),
    word_set (n := 13) (validReg _ (by decide)) _,(((((d.next).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),d.init.write.write.write.write.write⟩,p65⟩
  · simpa only [observe,marshalLog,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [addr]; exact ((word_set (n := 11) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)

def stageLog (p : Buffers) :=
  countLog p ++ splitLog p ++ fillLog p ++ marshalLog p

theorem stageArgs (e : Loaded load a) {h : Header} (d : Chosen a h s)
    (p : At (a := a) load s 154) :
    ∃ t, Runs a (stageLog (buffers a)) s t ∧ Marshalled a h t ∧ At (a := a) load t 186 := by
  obtain ⟨u,r,x,px⟩ := writeCount e d p
  obtain ⟨v,r',y,py⟩ := splitFields e x px
  obtain ⟨w,r'',z,pz⟩ := fill e y py
  obtain ⟨t,last,ready,pt⟩ := marshal e z pz
  exact ⟨t,((r.append r').append r'').append last,ready,pt⟩

end Quic.FrameStream.RISCV64
