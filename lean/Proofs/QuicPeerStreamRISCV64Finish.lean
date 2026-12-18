import Proofs.QuicPeerStreamRISCV64Output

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

variable {m : Bytes} {code offset : Address}

def publishLog (p : Buffers) : List Event :=
  [⟨p.entry + 186, 4, [(.write,p.output,8)]⟩,
   ⟨p.entry + 190, 4, [(.write,p.output + 8,8)]⟩,
   ⟨p.entry + 194, 2, []⟩]

theorem Publish.write (e : Loaded load a) (c : Publish a m s code offset) :
    ∃ t, Runs a (publishLog (buffers a)) s t ∧ Epilogue a m t ∧
      t.regs.get? .PC = some (address (buffers a).entry 196) ∧ HasWord t 10 (0) ∧
      bytes a t =
        Quic.StreamFree.Registered.written
          (Quic.StreamFree.Registered.written (bytes a s) a.b.output code)
          (a.b.output+8) offset := by
  obtain ⟨lo,hi,pos,align⟩ := e.geometry.answerWords
  have p68 := c.base.atPC e (off := 186) c.pc
  have allow68 : canWrite a.b (a.b.output) 8 :=
    ⟨.inr (.inr rfl),e.geometry.outputAlign,.inl lo⟩
  have r68 := one_store8 e p68 (by decide) (base := 21) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ c.output c.error 0 rfl
    (by change a.b.output+0 = _; bv_omega) allow68 e.geometry.outputAlign
  let u69 := storeStep load.actualEntry 186 s (a.physical (a.b.output)) 8 (code.setWidth (8*8))
  have p69 : At (a := a) load u69 190 := r68.2
  obtain ⟨f68,h68⟩ := store_at e c.base.frame p69.frame (off := 186) (w := code) allow68 rfl
  have m69 := c.base.store e lo f68 h68 c.base.sp.storeKeep
  have allow69 : canWrite a.b (a.b.output+8) 8 :=
    ⟨.inr (.inr rfl),align,.inl hi⟩
  have r69 := one_store8 e p69 (by decide) (base := 21) (src := 13)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ (HasWord.storeKeep c.output) (HasWord.storeKeep c.offsetEq) 8 rfl
    rfl allow69 align
  let u70 := storeStep load.actualEntry 190 u69 (a.physical (a.b.output+8)) 8 (offset.setWidth (8*8))
  have p70 : At (a := a) load u70 194 := r69.2
  obtain ⟨f69,h69⟩ := store_at e m69.frame p70.frame (off := 190) (w := offset) allow69 rfl
  have m70 := m69.store e hi f69 h69 m69.sp.storeKeep
  have r70 := one_addi e p70 (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl 0 rfl
  let u71 := regStep load.actualEntry 194 u70 10 (0)
  have p71 : At (a := a) load u71 196 := r70.2
  have v71 : HasWord u71 10 (0) := word_set (validReg _ (by decide)) _
  refine ⟨u71,?_,⟨m70.frame.mem p71.frame rfl,m70.view,m70.spill,
    m70.sp.regKeep (by decide)⟩,?_,v71,?_⟩
  · have run := (r68.1.append r69.1).append r70.1
    have o : s.regs.get? .x21 = some a.b.output := c.output
    have hp : HasWord u69 21 a.b.output := c.output.storeKeep
    have p : u69.regs.get? .x21 = some a.b.output := hp
    have first : reg s .x21 = a.b.output := by simp [reg,o]
    have second : reg u69 .x21 = a.b.output := by simp [reg,p]
    simp only [observe,e.width,first,second,List.cons_append,List.nil_append] at run
    unfold publishLog
    rw [e.entry]
    exact run
  · rw [e.entry]; exact p71.pc
  · rw [h68] at h69; exact h69

theorem Publish.finish (e : Loaded load a) (c : Publish a m s code offset) :
    ∃ t, Runs a (publishLog (buffers a) ++ exitLog (buffers a)) s t ∧ Done 0 a m t ∧
      wordAt (bytes a t) a.b.output = code ∧
      wordAt (bytes a t) (a.b.output+8) = offset := by
  obtain ⟨u,run,h,pc,status,mem⟩ := c.write e
  obtain ⟨t,ret,done,same⟩ := restore_exit e h pc status
  refine ⟨t,run.append ret,done,?_⟩
  rw [same,mem,wordWritten,wordPreserved _ _ _ a.b.output,wordWritten]
  · exact ⟨rfl,rfl⟩
  · exact .inr (Nat.le_of_eq e.geometry.answerWords.2.2.1.symm)

end Quic.PeerStream.RISCV64
