import Proofs.QuicStreamNewRISCV64Publish

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def successLog (p : Buffers) : List Event :=
  [⟨p.entry + 198, 2, []⟩]

theorem success_exit (e : Loaded load a)
    (c : Control a (install a.input.layout (original a) (request a) i) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 198))
    (pick : selected a.input.layout (original a) = some (i * StreamAt.stride)) :
    ∃ t, Runs a (successLog (buffers a) ++ exitLog (buffers a)) s t ∧
      Done a (result a.input.layout (original a) (request a)) t := by
  have status : StreamNew.status a.input.layout (original a) = 0 := by
    rw [StreamNew.status,pick]; rfl
  have p69 := c.atPC e (off := 198) pc
  have r69 := one_addi e p69 (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl 0 rfl
  let u70 := regStep load.actualEntry 198 s 10 0
  have p70 : At (a := a) load u70 200 := r69.2
  have path : Runs a (successLog (buffers a)) s u70 := by
    have r := r69.1
    simp only [observe,e.width] at r
    rw [successLog,e.entry]; exact r
  have v : HasWord u70 10 0 := word_set (validReg _ (by decide)) _
  have ctl : Control a (install a.input.layout (original a) (request a) i) u70 :=
    ⟨c.frame.mem p70.frame rfl,c.view,c.spill,c.sp.regKeep (by decide),c.state.regKeep (by decide)⟩
  obtain ⟨t,rest,done⟩ := restore_exit e ctl (by rw [e.entry]; exact p70.pc) (by rw [status]; exact v)
  refine ⟨t,path.append rest,?_⟩
  rw [result,pick]
  dsimp only
  rw [Nat.mul_div_cancel _ (by decide : 0 < StreamAt.stride)]
  exact done

def initialized (p : Buffers) (l : Layout) (i : Nat) (pending : Bool) :=
  pointerLog p ++
  connEvents p ++
  ownerLog p l i ++
  generationLog p l i ++
  identityLog p l i ++
  tagLog p l i ++
  prepareLog p l i ++
  flagsTestLog p ++
  (if pending then oriLog p else []) ++
  flagsLog p l i ++
  finalSizeLog p l i ++
  receiveLog p l i ++
  directLog p l i ++
  creditTestLog p ++
  (if pending then pendingLog p l else []) ++
  creditLog p l i ++
  priorLog p l i ++
  (relativeLog p ++ indexEvents p) ++
  publishLog p l ++
  (successLog p ++ exitLog p)

theorem initialized_exit (e : Loaded load a) (ok : i < a.input.layout.count)
    (pick : selected a.input.layout (original a) = some (i * StreamAt.stride))
    (chosen : Chosen a s i) :
    ∃ t, Runs a (initialized (buffers a) a.input.layout i ((StreamNew.decode (request a)).pending)) s t ∧
      Done a (result a.input.layout (original a) (request a)) t := by
  obtain ⟨u0,r0,loc⟩ := locate e chosen
  obtain ⟨u1,r1,b0,req,got⟩ := start_fields e ok loc
  obtain ⟨u2,r2,b1,req⟩ := owner_field e b0 req got
  obtain ⟨u3,r3,b2,req⟩ := generation_field e b1 req
  obtain ⟨u4,r4,b3,id,tag⟩ := identity_field e b2 req
  obtain ⟨u5,r5,b4,id⟩ := tag_field e b3 id tag
  obtain ⟨u6,r6,b,sel,mask⟩ := prepare_field e b4 id
  obtain ⟨u7,r7,b,sel,mask⟩ := flags_test e b sel mask
  obtain ⟨u8,r8,b,sel,mask⟩ := flags_value e b sel mask
  obtain ⟨u9,r9,b,sel⟩ := flags_field e b sel mask
  obtain ⟨u10,r10,b,sel⟩ := finalSize_field e b sel
  obtain ⟨u11,r11,b,sel⟩ := receive_field e b sel
  obtain ⟨u12,r12,b,sel,x,base⟩ := direct_field e b sel
  obtain ⟨u13,r13,b,_,x,base⟩ := credit_test e b sel x base
  obtain ⟨u14,r14,b,x,base⟩ := credit_value e b x base
  obtain ⟨u15,r15,b,base⟩ := credit_field e b x base
  obtain ⟨u16,r16,b⟩ := prior_field e b base
  obtain ⟨u17,r17,c,pc,got,conn⟩ := relative_index e b
  obtain ⟨u18,r18,c,pc⟩ := publish e c pc got conn ok
  obtain ⟨u19,r19,done⟩ := success_exit e c pc pick
  exact ⟨u19,(((((((((((((((((((r0.append r1).append r2).append r3).append r4).append r5).append r6).append r7).append r8).append r9).append r10).append r11).append r12).append r13).append r14).append r15).append r16).append r17).append r18).append r19),done⟩

end Quic.StreamNew.RISCV64
