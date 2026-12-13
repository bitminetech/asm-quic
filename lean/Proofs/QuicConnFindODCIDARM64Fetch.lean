import Expected.QuicConnFindODCIDARM64
import Proofs.QuicConnFindODCIDReference

namespace Quic.ConnFindODCID.ARM64

open Arm64 Quic.Put24.Contract Registered

def instructions : List Instr :=
  [.ldr .W64 .X64 false (g 9) (.Offset (g 4) 0),
   .addSubImm .W64 .SUBS .xzr (g 9) 32 false,
   .bCond .CC 220,
   .ldr .W64 .X64 false (g 10) (.Offset (g 0) 0),
   .addSubImm .W64 .SUBS .xzr (g 10) 20 false,
   .bCond .HI 216,
   .ldr .W64 .X64 false (g 11) (.Offset (g 3) 920),
   .ldr .W64 .X64 false (g 12) (.Offset (g 3) 912),
   .addSubShift .W64 .ADD (g 12) (g 3) (g 12) .LSL 0,
   .ldr .W64 .X64 false (g 1) (.Offset (g 1) 0),
   .cbz .W64 false (g 11) 196,
   .ldr .W32 .W32 false (g 9) (.Offset (g 12) 4),
   .cbz .W32 false (g 9) 168,
   .ldr .W64 .X64 false (g 9) (.Offset (g 12) 16),
   .cbz .W64 false (g 9) 160,
   .ldr .W64 .X64 false (g 9) (.Offset (g 12) 8),
   .addSubImm .W64 .SUBS .xzr (g 9) 1 false,
   .bCond .NE 148,
   .ldr .W64 .X64 false (g 9) (.Offset (g 12) 32),
   .addSubShift .W64 .SUBS .xzr (g 9) (g 1) .LSL 0,
   .bCond .NE 136,
   .ldr .W64 .X64 false (g 9) (.Offset (g 12) 232),
   .addSubShift .W64 .SUBS .xzr (g 9) (g 10) .LSL 0,
   .bCond .NE 124,
   .ldr .W64 .X64 false (g 9) (.Offset (g 0) 8),
   .ldr .W64 .X64 false (g 13) (.Offset (g 12) 240),
   .addSubShift .W64 .SUBS .xzr (g 9) (g 13) .LSL 0,
   .bCond .NE 108,
   .ldr .W64 .X64 false (g 9) (.Offset (g 0) 16),
   .ldr .W64 .X64 false (g 13) (.Offset (g 12) 248),
   .addSubShift .W64 .SUBS .xzr (g 9) (g 13) .LSL 0,
   .bCond .NE 92,
   .ldr .W64 .X64 false (g 9) (.Offset (g 0) 24),
   .ldr .W64 .X64 false (g 13) (.Offset (g 12) 256),
   .addSubShift .W64 .SUBS .xzr (g 9) (g 13) .LSL 0,
   .bCond .NE 76,
   .ldr .W64 .X64 false (g 9) (.Offset (g 2) 0),
   .ldr .W64 .X64 false (g 13) (.Offset (g 12) 40),
   .addSubShift .W64 .SUBS .xzr (g 9) (g 13) .LSL 0,
   .bCond .NE 60,
   .ldr .W64 .X64 false (g 9) (.Offset (g 2) 8),
   .ldr .W64 .X64 false (g 13) (.Offset (g 12) 48),
   .addSubShift .W64 .SUBS .xzr (g 9) (g 13) .LSL 0,
   .bCond .NE 44,
   .ldr .W64 .X64 false (g 9) (.Offset (g 2) 16),
   .ldr .W64 .X64 false (g 13) (.Offset (g 12) 56),
   .addSubShift .W64 .SUBS .xzr (g 9) (g 13) .LSL 0,
   .bCond .NE 28,
   .ldr .W64 .X64 false (g 9) (.Offset (g 2) 24),
   .ldr .W64 .X64 false (g 13) (.Offset (g 12) 64),
   .addSubShift .W64 .SUBS .xzr (g 9) (g 13) .LSL 0,
   .bCond .NE 12,
   .addSubShift .W64 .SUB (g 12) (g 12) (g 3) .LSL 0,
   .b 28,
   .addSubImm .W64 .ADD (g 12) (g 12) 2520 false,
   .addSubImm .W64 .SUB (g 11) (g 11) 1 false,
   .b (-184),
   .moveWide .W64 .MOVZ (g 0) 1 0,
   .ret (g 30),
   .moveWide .W64 .MOVZ (g 12) 0 0,
   .str .X64 (g 12) (.Offset (g 5) 0),
   .moveWide .W64 .MOVZ (g 0) 0 0,
   .ret (g 30)]

theorem imageDecodes : words.map decode = instructions.map some := by decide +kernel

theorem imageMatches (os : OS) :
    (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec = image os.profile := by
  cases os <;> decide +kernel

def atSite (i : Fin words.length) : Instr :=
  instructions[i.val]'(by exact i.isLt)

def ip (base : Word) (i : Nat) : Word := base + BitVec.ofNat 64 (4 * i)

theorem loadedAt {base : Word} {m : Memory} (imageLoaded : HasImage base m)
    (i : Fin words.length) : (program base).fetchMem m (ip base i.val) = some (atSite i) := by
  obtain ⟨aligned, executable, word⟩ := imageLoaded i
  have decoded : decode words[i.val] = some (atSite i) := by
    have atIndex := congrArg (fun l : List (Option Instr) => l[i.val]?) imageDecodes
    dsimp only at atIndex
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atIndex
    exact Option.some.inj atIndex
  simp only [ip, program, Program.fetchMem, aligned, executable, word, decoded, Bool.not_true]
  rfl

theorem fetchedAt {base target : Word} {s t u : State} {events : Trace}
    (site : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = ip base site.val) (notReturn : ip base site.val ≠ target)
    (next : (program base).evalInst (atSite site) s = t)
    (tail : Fetched (program base) target t events u) :
    Fetched (program base) target s
      ⟨⟨.fetch,s.pc,4⟩ :: events.fetches, observe s (atSite site) ++ events.data⟩ u := by
  apply Fetched.next running (pc ▸ notReturn)
  · rw [pc]
    exact loadedAt loaded site
  · rw [next]
    exact tail

theorem unique {prog : Program} {target : Word} {s a b : State} {left right : Trace}
    (ha : Fetched prog target s left a) (hb : Fetched prog target s right b) :
    a = b ∧ left = right := by
  induction ha generalizing right b with
  | done s pc => cases hb with
    | done => exact ⟨rfl,rfl⟩
    | next _ other => exact (other pc).elim
  | next _ separate instruction _ ih =>
    cases hb with
    | done _ pc => exact (separate pc).elim
    | next _ _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl,rfl⟩ := ih remaining
      exact ⟨rfl,rfl⟩

end Quic.ConnFindODCID.ARM64
