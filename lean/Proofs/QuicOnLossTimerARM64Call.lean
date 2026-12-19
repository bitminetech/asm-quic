import Proofs.QuicOnLossTimerARM64SpaceBack
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

theorem pnInputAddr (os : OS) (b : Buffers) :
    b.pnInput os.profile = frameBase b + 112 := by
  rw [Buffers.pnInput,work_eq,← frame_eq _ os,BitVec.add_assoc]
  cases os <;> rfl

theorem pnOutputAddr (os : OS) (b : Buffers) :
    b.pnOutput os.profile = frameBase b + 120 := by
  rw [Buffers.pnOutput,work_eq,← frame_eq _ os,BitVec.add_assoc]
  cases os <;> rfl


theorem target0 (e : Loaded load a) :
    a.b.entry + 56 + (-6184) = a.b.child .space := by
  have dst := destination e.link e.located e.incoming.1 0
  have target : (callSite os.profile 0).kind = .space := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 0).entry - (linkMap os.profile).entry =
      56 + (-6184 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume0 (os : OS) (b : Buffers) :
    b.resume os.profile 0 = b.entry + 60 := by cases os <;> rfl

theorem target1 (e : Loaded load a) :
    a.b.entry + 124 + (-1436) = a.b.child .detect := by
  have dst := destination e.link e.located e.incoming.1 1
  have target : (callSite os.profile 1).kind = .detect := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 1).entry - (linkMap os.profile).entry =
      124 + (-1436 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume1 (os : OS) (b : Buffers) :
    b.resume os.profile 1 = b.entry + 128 := by cases os <;> rfl

theorem target2 (e : Loaded load a) :
    a.b.entry + 140 + (-3532) = a.b.child .tidy := by
  have dst := destination e.link e.located e.incoming.1 2
  have target : (callSite os.profile 2).kind = .tidy := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 2).entry - (linkMap os.profile).entry =
      140 + (-3532 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume2 (os : OS) (b : Buffers) :
    b.resume os.profile 2 = b.entry + 144 := by cases os <;> rfl

theorem target3 (e : Loaded load a) :
    a.b.entry + 152 + (-616) = a.b.child .timer := by
  have dst := destination e.link e.located e.incoming.1 3
  have target : (callSite os.profile 3).kind = .timer := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 3).entry - (linkMap os.profile).entry =
      152 + (-616 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume3 (os : OS) (b : Buffers) :
    b.resume os.profile 3 = b.entry + 156 := by cases os <;> rfl

theorem target4 (e : Loaded load a) :
    a.b.entry + 184 + (-6312) = a.b.child .space := by
  have dst := destination e.link e.located e.incoming.1 4
  have target : (callSite os.profile 4).kind = .space := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 4).entry - (linkMap os.profile).entry =
      184 + (-6312 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume4 (os : OS) (b : Buffers) :
    b.resume os.profile 4 = b.entry + 188 := by cases os <;> rfl

theorem target5 (e : Loaded load a) :
    a.b.entry + 248 + (-5976) = a.b.child .period := by
  have dst := destination e.link e.located e.incoming.1 5
  have target : (callSite os.profile 5).kind = .period := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 5).entry - (linkMap os.profile).entry =
      248 + (-5976 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume5 (os : OS) (b : Buffers) :
    b.resume os.profile 5 = b.entry + 252 := by cases os <;> rfl

theorem target6 (e : Loaded load a) :
    a.b.entry + 348 + (-6476) = a.b.child .space := by
  have dst := destination e.link e.located e.incoming.1 6
  have target : (callSite os.profile 6).kind = .space := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 6).entry - (linkMap os.profile).entry =
      348 + (-6476 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume6 (os : OS) (b : Buffers) :
    b.resume os.profile 6 = b.entry + 352 := by cases os <;> rfl

theorem target7 (e : Loaded load a) :
    a.b.entry + 400 + (-6528) = a.b.child .space := by
  have dst := destination e.link e.located e.incoming.1 7
  have target : (callSite os.profile 7).kind = .space := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 7).entry - (linkMap os.profile).entry =
      400 + (-6528 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume7 (os : OS) (b : Buffers) :
    b.resume os.profile 7 = b.entry + 404 := by cases os <;> rfl

theorem target8 (e : Loaded load a) :
    a.b.entry + 456 + 72 = a.b.child .unacked := by
  have dst := destination e.link e.located e.incoming.1 8
  have target : (callSite os.profile 8).kind = .unacked := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 8).entry - (linkMap os.profile).entry =
      456 + (72 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume8 (os : OS) (b : Buffers) :
    b.resume os.profile 8 = b.entry + 460 := by cases os <;> rfl

theorem target9 (e : Loaded load a) :
    a.b.entry + 492 + (-956) = a.b.child .timer := by
  have dst := destination e.link e.located e.incoming.1 9
  have target : (callSite os.profile 9).kind = .timer := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 9).entry - (linkMap os.profile).entry =
      492 + (-956 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc] <;> rfl

theorem resume9 (os : OS) (b : Buffers) :
    b.resume os.profile 9 = b.entry + 496 := by cases os <;> rfl

theorem Across.refl (s : State) : Across s s := ⟨rfl,rfl,rfl,rfl⟩

theorem Across.trans {u : State} (h : Across s t) (g : Across t u) : Across s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,g.2.2.2.trans h.2.2.2⟩

structure Depart (a : Invocation os) (k : Lookup) (x : Address) (s t : State) : Prop where
  child : SpaceStart a k x t
  anchor : Anchored a t
  keeps : Across s t

end Quic.OnLossTimer.ARM64
