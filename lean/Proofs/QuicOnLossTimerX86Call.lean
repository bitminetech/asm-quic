import Proofs.QuicOnLossTimerX86SpaceBack
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

theorem pnInputAddr (os : OS) (b : Buffers) :
    b.pnInput os.profile = frameBase b + 48 := by
  rw [Buffers.pnInput,work_eq,← frame_eq _ os,BitVec.add_assoc]
  cases os <;> rfl

theorem pnOutputAddr (os : OS) (b : Buffers) :
    b.pnOutput os.profile = frameBase b + 56 := by
  rw [Buffers.pnOutput,work_eq,← frame_eq _ os,BitVec.add_assoc]
  cases os <;> rfl


theorem callWord (e : Loaded load a) :
    Cell os.profile a.b (frameBase a.b - 8) := by
  have st := e.geometry.callArea
  have al := e.geometry.child_aligned
  have width : os.profile.stack = 8 := by cases os <;> rfl
  rw [width] at st al
  have eq : a.b.childSP os.profile = frameBase a.b - 8 := by
    rw [Buffers.childSP,frame_eq _ os,width];rfl
  rw [eq] at st al
  exact ⟨Geometry.inStack st,st,subvalid e.geometry.scratch st,by omega⟩

theorem callLocal (e : Loaded load a) : Local a (frameBase a.b - 8) := by
  have g := e.geometry
  have eq : a.b.childSP os.profile = frameBase a.b - 8 := by
    rw [Buffers.childSP,frame_eq _ os,show os.profile.stack = 8 by cases os <;> rfl];rfl
  unfold Local
  rw [←eq,g.child_nat,frame_eq _ os]
  omega

theorem target0 (e : Loaded load a) :
    a.b.entry + 44+5 + (-6081) = a.b.child .space := by
  have dst := destination e.link e.located e.incoming.1 0
  have target : (callSite os.profile 0).kind = .space := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 0).entry - (linkMap os.profile).entry =
      44 + (-6076 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc,BitVec.add_assoc];rfl

theorem resume0 (os : OS) (b : Buffers) :
    b.resume os.profile 0 = b.entry + 49 := by cases os <;> rfl

theorem target1 (e : Loaded load a) :
    a.b.entry + 112+5 + (-1461) = a.b.child .detect := by
  have dst := destination e.link e.located e.incoming.1 1
  have target : (callSite os.profile 1).kind = .detect := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 1).entry - (linkMap os.profile).entry =
      112 + (-1456 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc,BitVec.add_assoc];rfl

theorem resume1 (os : OS) (b : Buffers) :
    b.resume os.profile 1 = b.entry + 117 := by cases os <;> rfl

theorem target2 (e : Loaded load a) :
    a.b.entry + 134+5 + (-3595) = a.b.child .tidy := by
  have dst := destination e.link e.located e.incoming.1 2
  have target : (callSite os.profile 2).kind = .tidy := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 2).entry - (linkMap os.profile).entry =
      134 + (-3590 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc,BitVec.add_assoc];rfl

theorem resume2 (os : OS) (b : Buffers) :
    b.resume os.profile 2 = b.entry + 139 := by cases os <;> rfl

theorem target3 (e : Loaded load a) :
    a.b.entry + 149+5 + (-602) = a.b.child .timer := by
  have dst := destination e.link e.located e.incoming.1 3
  have target : (callSite os.profile 3).kind = .timer := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 3).entry - (linkMap os.profile).entry =
      149 + (-597 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc,BitVec.add_assoc];rfl

theorem resume3 (os : OS) (b : Buffers) :
    b.resume os.profile 3 = b.entry + 154 := by cases os <;> rfl

theorem target4 (e : Loaded load a) :
    a.b.entry + 186+5 + (-6223) = a.b.child .space := by
  have dst := destination e.link e.located e.incoming.1 4
  have target : (callSite os.profile 4).kind = .space := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 4).entry - (linkMap os.profile).entry =
      186 + (-6218 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc,BitVec.add_assoc];rfl

theorem resume4 (os : OS) (b : Buffers) :
    b.resume os.profile 4 = b.entry + 191 := by cases os <;> rfl

theorem target5 (e : Loaded load a) :
    a.b.entry + 251+5 + (-5968) = a.b.child .period := by
  have dst := destination e.link e.located e.incoming.1 5
  have target : (callSite os.profile 5).kind = .period := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 5).entry - (linkMap os.profile).entry =
      251 + (-5963 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc,BitVec.add_assoc];rfl

theorem resume5 (os : OS) (b : Buffers) :
    b.resume os.profile 5 = b.entry + 256 := by cases os <;> rfl

theorem target6 (e : Loaded load a) :
    a.b.entry + 354+5 + (-6391) = a.b.child .space := by
  have dst := destination e.link e.located e.incoming.1 6
  have target : (callSite os.profile 6).kind = .space := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 6).entry - (linkMap os.profile).entry =
      354 + (-6386 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc,BitVec.add_assoc];rfl

theorem resume6 (os : OS) (b : Buffers) :
    b.resume os.profile 6 = b.entry + 359 := by cases os <;> rfl

theorem target7 (e : Loaded load a) :
    a.b.entry + 402+5 + (-6439) = a.b.child .space := by
  have dst := destination e.link e.located e.incoming.1 7
  have target : (callSite os.profile 7).kind = .space := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 7).entry - (linkMap os.profile).entry =
      402 + (-6434 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc,BitVec.add_assoc];rfl

theorem resume7 (os : OS) (b : Buffers) :
    b.resume os.profile 7 = b.entry + 407 := by cases os <;> rfl

theorem target8 (e : Loaded load a) :
    a.b.entry + 459+5 + 64 = a.b.child .unacked := by
  have dst := destination e.link e.located e.incoming.1 8
  have target : (callSite os.profile 8).kind = .unacked := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 8).entry - (linkMap os.profile).entry =
      459 + (69 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc,BitVec.add_assoc];rfl

theorem resume8 (os : OS) (b : Buffers) :
    b.resume os.profile 8 = b.entry + 464 := by cases os <;> rfl

theorem target9 (e : Loaded load a) :
    a.b.entry + 507+5 + (-960) = a.b.child .timer := by
  have dst := destination e.link e.located e.incoming.1 9
  have target : (callSite os.profile 9).kind = .timer := by cases os <;> rfl
  rw [target] at dst
  have offset : (callSite os.profile 9).entry - (linkMap os.profile).entry =
      507 + (-955 : Address) := by cases os <;> rfl
  rw [dst,offset]
  rw [BitVec.add_assoc,BitVec.add_assoc];rfl

theorem resume9 (os : OS) (b : Buffers) :
    b.resume os.profile 9 = b.entry + 512 := by cases os <;> rfl

theorem Across.refl (s : Cpu) : Across s s := ⟨rfl,rfl,rfl,rfl⟩

theorem Across.trans {u : Cpu} (h : Across s t) (g : Across t u) : Across s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,g.2.2.2.trans h.2.2.2⟩

structure Depart (a : Invocation os) (k : Lookup) (x : Address) (s t : Cpu) : Prop where
  child : SpaceStart a k x t
  anchor : Anchored a t
  keeps : Across s t

end Quic.OnLossTimer.X86_64
