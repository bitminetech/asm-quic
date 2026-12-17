import Proofs.QuicStreamNewARM64Publish

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def successLog (p : Buffers) : List Event :=
  [⟨p.entry + 228, 4, []⟩]

theorem success_exit (e : Loaded load a)
    (c : Control a (install a.input.layout (original a) (request a) i) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 228)
    (pick : selected a.input.layout (original a) = some (i * StreamAt.stride)) :
    ∃ t, Runs a (successLog (buffers a) ++ exitLog (buffers a)) s t ∧
      Done a (result a.input.layout (original a) (request a)) t := by
  have status : StreamNew.status a.input.layout (original a) = 0 := by
    rw [StreamNew.status,pick]; rfl
  have p57 := c.atPC (off := 228) pc
  let u58 := opd2800000 s
  have r57 := site57 e p57
  have p58 : At a u58 232 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p57.pc,BitVec.add_assoc]
    rfl
  have path : Runs a (successLog (buffers a)) s u58 := by
    simp only [observe] at r57
    exact r57
  have ctl : Control a (install a.input.layout (original a) (request a) i) u58 :=
    ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩
  obtain ⟨t,rest,done⟩ := restore_exit e ctl p58.pc (by rw [status]; rfl)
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
  flagsLog p l i ++
  finalSizeLog p l i ++
  receiveLog p l i ++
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
  obtain ⟨u4,r4,b4,id⟩ := identity_field e b2 req
  obtain ⟨u5,r5,b,test⟩ := flags_field e b4 id
  obtain ⟨u6,r6,b,test⟩ := finalSize_field e b test
  obtain ⟨u7,r7,b,test⟩ := receive_field e b test
  obtain ⟨u8,r8,b⟩ := credit_field e b test
  obtain ⟨u9,r9,b⟩ := prior_field e b
  obtain ⟨u10,r10,c,pc,got,conn⟩ := relative_index e b
  obtain ⟨u11,r11,c,pc⟩ := publish e c pc got conn ok
  obtain ⟨u12,r12,done⟩ := success_exit e c pc pick
  exact ⟨u12,((((((((((((r0.append r1).append r2).append r3).append r4).append r5).append r6).append r7).append r8).append r9).append r10).append r11).append r12),done⟩

end Quic.StreamNew.ARM64
