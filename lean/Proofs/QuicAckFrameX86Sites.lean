import Proofs.QuicAckFrameDeposit
import Proofs.QuicAckFrameX86Push
import Proofs.QuicAckFrameX86Return

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
def putBegin (k : Fin 6) : Nat := [86, 196, 272, 350, 448, 526][k.val]!

def displacement (k : Fin 6) : BitVec 64 :=
  ([-65741, -65851, -65927, -66005, -66103, -66181] : List (BitVec 64))[k.val]!

theorem toPut (e : Loaded l a) (k : Fin 6) :
    a.b.entry + BitVec.ofNat 64 (putBegin k + 34) + 5 + displacement k = a.b.child .put := by
  have all : ∀ k : Fin 6, (callSite os.profile k).entry - (linkMap os.profile).entry =
      BitVec.ofNat 64 (putBegin k + 34) + 5 + displacement k := by
    cases os <;> decide +kernel
  rw [← e.bound.child k,(a.calls k).entryIdentity,(e.link k).1,(e.link k).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.add_assoc (BitVec.ofNat 64 (putBegin k + 34))]
  exact slide _ _ _ _ (all k)

theorem fromPut (e : Loaded l a) (k : Fin 6) :
    continuation (a.calls k) = a.b.entry + BitVec.ofNat 64 (putBegin k + 39) := by
  have all : ∀ k : Fin 6, putOffset os.profile k + (os.profile).callLength =
      putBegin k + 39 := by cases os <;> decide +kernel
  rw [continuation,e.bound.call k,BitVec.add_assoc,← BitVec.ofNat_add,all]

theorem putAt0 (e : Loaded l a) (h : At a s (putBegin k + 0)) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rsi), 5⟩] s (op4889742410 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site26 e h
  · exact site54 e h
  · exact site72 e h
  · exact site91 e h
  · exact site114 e h
  · exact site133 e h

theorem putAt5 (e : Loaded l a) (h : At a s (putBegin k + 5)) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.imm 8), 9⟩] s (op48c744241808000000 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site27 e h
  · exact site55 e h
  · exact site73 e h
  · exact site92 e h
  · exact site115 e h
  · exact site134 e h

theorem putAt14 (e : Loaded l a) (h : At a s (putBegin k + 14)) :
    Runs a [observe s ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩] s (op48897c2430 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site28 e h
  · exact site56 e h
  · exact site74 e h
  · exact site93 e h
  · exact site116 e h
  · exact site135 e h

theorem putAt19 (e : Loaded l a) (h : At a s (putBegin k + 19)) :
    Runs a [observe s ⟨.lea .q .rdi {base := some .rsp, disp := 16}, 5⟩] s (op488d7c2410 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site29 e h
  · exact site57 e h
  · exact site75 e h
  · exact site94 e h
  · exact site117 e h
  · exact site136 e h

theorem putAt24 (e : Loaded l a) (h : At a s (putBegin k + 24)) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩] s (op488d742418 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site30 e h
  · exact site58 e h
  · exact site76 e h
  · exact site95 e h
  · exact site118 e h
  · exact site137 e h

theorem putAt29 (e : Loaded l a) (h : At a s (putBegin k + 29)) :
    Runs a [observe s ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩] s (op488d542420 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site31 e h
  · exact site59 e h
  · exact site77 e h
  · exact site96 e h
  · exact site119 e h
  · exact site138 e h

def callWriter (k : Fin 6) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := s.rip+5+(displacement k)}

theorem putAt34 (e : Loaded l a) (h : At a s (putBegin k + 34))
    (h1 : canonical (s.rip+5+(displacement k)) = true) :
    Runs a [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (callWriter k s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site32 e h h1
  · exact site60 e h h1
  · exact site78 e h h1
  · exact site97 e h h1
  · exact site120 e h h1
  · exact site139 e h h1

theorem putAt39 (e : Loaded l a) (h : At a s (putBegin k + 39)) :
    Runs a [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩] s (op85c0 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site33 e h
  · exact site61 e h
  · exact site79 e h
  · exact site98 e h
  · exact site121 e h
  · exact site140 e h

theorem putAt41 (e : Loaded l a) (h : At a s (putBegin k + 41)) :
    Runs a [observe s ⟨.jcc .e 2, 2⟩] s (op7402 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site34 e h
  · exact site62 e h
  · exact site80 e h
  · exact site99 e h
  · exact site122 e h
  · exact site141 e h

theorem putAt45 (e : Loaded l a) (h : At a s (putBegin k + 45)) :
    Runs a [observe s ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 48}), 5⟩] s (op488b7c2430 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site36 e h
  · exact site64 e h
  · exact site82 e h
  · exact site101 e h
  · exact site124 e h
  · exact site143 e h

theorem putAt50 (e : Loaded l a) (h : At a s (putBegin k + 50)) :
    Runs a [observe s ⟨.lea .q .rsi {base := some .rsp, disp := 40}, 5⟩] s (op488d742428 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site37 e h
  · exact site65 e h
  · exact site83 e h
  · exact site102 e h
  · exact site125 e h
  · exact site144 e h

theorem putAt55 (e : Loaded l a) (h : At a s (putBegin k + 55)) :
    Runs a [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩] s (op488b542420 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site38 e h
  · exact site66 e h
  · exact site84 e h
  · exact site103 e h
  · exact site126 e h
  · exact site145 e h

theorem putAt60 (e : Loaded l a) (h : At a s (putBegin k + 60)) :
    Runs a [observe s ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩] s (op4889d1 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site39 e h
  · exact site67 e h
  · exact site85 e h
  · exact site104 e h
  · exact site127 e h
  · exact site146 e h

theorem putAt65 (e : Loaded l a) (h : At a s (putBegin k + 65)) :
    Runs a [observe s ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩] s (op4889f8 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site41 e h
  · exact site69 e h
  · exact site87 e h
  · exact site106 e h
  · exact site129 e h
  · exact site148 e h

end Quic.AckFrame.X86_64
