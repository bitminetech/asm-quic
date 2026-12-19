import Proofs.QuicTPReadX86LimitReload

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def tests : List LimitTest :=
  [.idle,.udp,.maxData,.localStream,.remoteStream,.streams,.uniStreams,.exponent,.delay,.cidLimit]

def testEntry : List LimitTest → Nat
  | [] => 1308
  | j :: _ => limitFrom j

def adjacent : List LimitTest → Prop
  | [] => True
  | j :: js => limitNext j = testEntry js ∧ adjacent js

theorem testLayout : adjacent tests := by
  simp only [tests,adjacent]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def destination (key : Nat) : List LimitTest → Nat
  | [] => 1308
  | j :: js => if key ≠ j.key then destination key js else limitHit j

def casesLog (b : Buffers) (key : Nat) : List LimitTest → List Event
  | [] => []
  | j :: js => limitLog j b ++ if key ≠ j.key then casesLog b key js else []

theorem casesLength (b : Buffers) (key : Nat) (js : List LimitTest) :
    (casesLog b key js).length ≤ 2 * js.length := by
  induction js with
  | nil => simp [casesLog]
  | cons j js ih =>
    rw [casesLog,List.length_append,List.length_cons]
    have size : (limitLog j b).length = 2 := rfl
    split
    · omega
    · rw [List.length_nil];omega

theorem testList (js : List LimitTest) (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s (testEntry js) cur wire q)
    (data : Scalar a s key last n) (known : key ≤ 16) (layout : adjacent js) :
    ∃ t, Route engine os.profile a.b c ((casesLog a.b key js).map Observation.step) s t ∧
      LoopAt a t (destination key js) cur wire q ∧ Scalar a t key last n := by
  induction js generalizing s with
  | nil => exact ⟨s,.block (.nil s) Scoped.empty,h,data⟩
  | cons j js ih =>
    obtain ⟨u,path,stage,info⟩ := limitCase j e c h data known
    rw [casesLog,destination]
    by_cases miss : key ≠ j.key
    · rw [if_pos miss,layout.1] at stage
      obtain ⟨t,r,finish,kept⟩ := ih stage info layout.2
      rw [if_pos miss,if_pos miss,List.map_append]
      exact ⟨t,path.append r,finish,kept⟩
    · rw [if_neg miss] at stage
      rw [if_neg miss,if_neg miss,List.append_nil]
      exact ⟨u,path,stage,info⟩

def reloadLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+635,5,[(.read,cell p b 8,8)]⟩]

theorem reloadScope (e : Loaded l a) : Scoped os.profile a.b (reloadLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 635)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8))
      (show reads os.profile a.b (cell os.profile a.b 8) 8 from
        .inr (.inr (g.frameRead (d := 8) (by cases os <;> decide) (by decide)))))) ?_
  exact .empty

theorem reloadTag (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 635 cur wire q) (args : IntegerArgs a s key last)
    (val : s.regs.rdx = BitVec.ofNat 64 n.val) :
    ∃ t, Route engine os.profile a.b c ((reloadLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 640 cur wire q ∧ Scalar a t key last n := by
  have step := reloadOpStep0 e h.frame h.live h.pc
  have path : Path engine os.profile a.b (reloadLog os.profile a.b) s (reloadOp0 s) := by
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.pc,h.sp,cell,reloadLog] using step
  have pc : (reloadOp0 s).rip = a.b.entry + 640 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have tag : (reloadOp0 s).regs.rcx = BitVec.ofNat 64 key := by
    change s.mem.readSize .q (s.regs.rsp+8) = _
    rw [h.sp]
    change s.mem.readSize .q (cell os.profile a.b 8) = _
    rw [read_word _ _ (e.geometry.frameFit (d := 8) (by cases os <;> decide)),args.tag]
  exact ⟨_,.block path (reloadScope e),
    ⟨h.frame.sameMem rfl,h.live,pc,h.sp,h.conn,h.cursor,h.stop,h.stage,h.df,h.ambient,h.mem⟩,
    ⟨⟨args.tag,args.finish⟩,tag,val⟩⟩

def findLog (p : Profile) (b : Buffers) (key : Nat) : List Event :=
  reloadLog p b ++ casesLog b key tests

theorem findLength (p : Profile) (b : Buffers) (key : Nat) :
    (findLog p b key).length ≤ 21 := by
  have hi : (casesLog b key tests).length ≤ 20 := casesLength b key tests
  rw [findLog,List.length_append]
  have len : (reloadLog p b).length = 1 := rfl
  omega

theorem findLimit (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 635 cur wire q) (args : IntegerArgs a s key last)
    (val : s.regs.rdx = (BitVec.ofNat 64 n.val)) (known : key ≤ 16) :
    ∃ t, Route engine os.profile a.b c ((findLog os.profile a.b key).map Observation.step) s t ∧
      LoopAt a t (destination key tests) cur wire q ∧ Scalar a t key last n := by
  obtain ⟨u,path,start,info⟩ := reloadTag e c h args val
  obtain ⟨t,r,finish,data⟩ := testList tests e c start info known testLayout
  rw [findLog,List.map_append]
  exact ⟨t,path.append r,finish,data⟩

end Quic.TPRead.X86_64
