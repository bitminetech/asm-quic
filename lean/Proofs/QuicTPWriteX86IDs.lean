import Proofs.QuicTPWriteX86Original

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

def advanceLog (b : Buffers) : List Event := [⟨b.entry+593,3,[]⟩]

theorem Cursor.advance (h : Cursor a m xs 593 s) (e : Loaded l a) :
    ∃ t, Runs a (advanceLog a.b) s t ∧ Scoped os.profile a.b (advanceLog a.b) ∧
      Cursor a m xs 596 t ∧ t.regs.rax = dest a.b xs.length := by
  have steps := site148 e h.pc
  simp [observe,h.pc.pc] at steps
  refine ⟨op4889f8 s,steps,?_,⟨⟨?_,h.pc.live,h.pc.frame⟩,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩,h.dst⟩
  · exact Scoped.cons (e.geometry.observed (d := 593) (by rw [size os];decide) (by decide) noAccess) Scoped.empty
  · change s.rip + 3 = _
    rw [h.pc.pc,BitVec.add_assoc];rfl
  · intro j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def idsLog (b : Buffers) (x : Input) :=
  let off := (limits x ++ [12,0,15,8] ++ x.source).length
  sourceLog b (limits x).length ++ roleLog b ++
    if x.server then originalLog b off ++ copyLog b 7 (b.connection+240) (off+2) x.original.length ++ advanceLog b
    else []

theorem idsLength (b : Buffers) (valid : Valid x) : (idsLog b x).length ≤ 49 := by
  have := valid.original
  unfold idsLog
  dsimp only
  split <;> simp only [List.length_append,sourceLength,copyLength,roleLog,originalLog,advanceLog,
    List.length_cons,List.length_nil] <;> omega

theorem Cursor.ids {m₀ : Bytes} (h : Cursor a m (limits x) 518 s)
    (e : Loaded l a) (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀) :
    ∃ t, Runs a (idsLog a.b x) s t ∧ Scoped os.profile a.b (idsLog a.b x) ∧
      Cursor a m (reference x input.valid) 596 t ∧ t.regs.rax = dest a.b (reference x input.valid).length := by
  obtain ⟨u,first,scope,c⟩ := h.sourceID e input initial
  obtain ⟨v,next,allowed,d,out⟩ := c.role e input initial
  have run := first.append next
  have safe := scope.append allowed
  rw [wire,idsLog]
  cases role : x.server <;> rw [role] at d
  · simp only [Bool.false_eq_true,if_false,List.append_nil] at *
    exact ⟨v,run,safe,d,out⟩
  · have len := limitsBound x
    have short := input.valid.original
    have src := input.valid.source
    simp only [if_true] at d ⊢
    obtain ⟨w,steps,localScope,header,ptr,count⟩ :=
      d.originalHeader e input initial role out (by simp [src];omega)
    have readable := FromBytes.borrow (d := 240) e.geometry (initial.compose header.data.stable)
      (by omega) input.original
    have ready : Cursor a m (limits x ++ [12,0,15,8] ++ x.source ++
        [0,UInt8.ofNat x.original.length]) (moveBase 7) w := header
    obtain ⟨t,copy,copyScope,done⟩ := ready.copyID e readable (by simp [src];omega) ptr count
    rw [List.length_append] at copy copyScope
    rw [← List.append_assoc _ [0,UInt8.ofNat x.original.length] x.original]
    obtain ⟨z,move,moveScope,final,last⟩ := Cursor.advance done e
    exact ⟨z,run.append ((steps.append copy).append move),
      safe.append ((localScope.append copyScope).append moveScope),final,last⟩

end Quic.TPWrite.X86_64
