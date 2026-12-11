import Models.QuicZeroARM64
import Expected.QuicZeroContract

namespace Quic.Zero.ARM64
open Arm64

def DecodeExpected : Prop := words.map decode = instructions.map some

def FetchExpected : Prop :=
  ∀ base mem, HasImage base mem → ∀ i : Fin words.length,
    (program base).fetchMem mem (site base i.val) = some (instructions[i.val]'(by exact i.isLt))

def coreTrace (entry dst : Address) (width : Nat) : List Event :=
  let first := if width = 8 then 1 else 6
  let store := if width = 8 then 3 else 7
  (List.range (store - first)).map (fun j => (site entry (first + j), none, none)) ++
  [(site entry store, none, some (dst, width)),
   (site entry (store + 1), none, none), (site entry (store + 2), none, none)]

def getDst (s : State) := s.readReg64 .x0
def getCount (s : State) := s.readReg64 .x1

def comparison (s : State) : PState := (AddWithCarry64 (getCount s) (~~~8#64) true).2

def chunkWidth (eight : Bool) : Nat := if eight then 8 else 1
def chunkHead (eight : Bool) : Nat := if eight then 1 else 6

def loopTrace (entry dst : Address) (n : Nat) (eight : Bool) : List Event :=
  if chunkWidth eight ≤ n then
    let width := chunkWidth eight
    coreTrace entry dst width ++
      loopTrace entry (address dst width) (n - width) eight
  else if eight then
    [(site entry 1, none, none), (site entry 2, none, none)] ++ loopTrace entry dst n false
  else
    [(site entry 6, none, none), (site entry 10, none, none), (site entry 11, none, none)]
termination_by 2 * n + if eight then 1 else 0
decreasing_by
  · cases eight <;> simp [chunkWidth] at * <;> omega
  · simp_all

def expectedTrace (entry dst countPointer : Address) (n : Nat) : List Event :=
  (entry, some (countPointer, 8), none) :: loopTrace entry dst n true

def chunkMemory (s : State) (eight : Bool) : Memory :=
  if eight then s.mem.write64 (getDst s) 0 else s.mem.write8 (getDst s) 0

def chunkAfter (entry : Address) (s : State) (eight : Bool) : State :=
  let n := chunkWidth eight
  let status := if eight then s.setPState (comparison s) else s
  let advanced := (status.setMem (chunkMemory s eight)).writeReg64 .x0 (address (getDst s) n)
  (advanced.writeReg64 .x1 (getCount s - BitVec.ofNat 64 n)).setPC (site entry (chunkHead eight))

def ChunkExpected : Prop :=
  ∀ entry s eight, s.pc = site entry (chunkHead eight) → HasImage entry s.mem →
    s.status = .Running → chunkWidth eight ≤ (getCount s).toNat →
    s.mem.canWrite (getDst s) (chunkWidth eight) = true →
    (∀ i, i < chunkWidth eight → ∀ j, j < words.length * 4 →
      address (getDst s) i ≠ address entry j) →
    Executes entry (coreTrace entry (getDst s) (chunkWidth eight)) s (chunkAfter entry s eight)

def WordChunkExpected : Prop :=
  ∀ entry s, s.pc = site entry (chunkHead true) → HasImage entry s.mem →
    s.status = .Running → chunkWidth true ≤ (getCount s).toNat →
    s.mem.canWrite (getDst s) (chunkWidth true) = true →
    (∀ i, i < chunkWidth true → ∀ j, j < words.length * 4 →
      address (getDst s) i ≠ address entry j) →
    Executes entry (coreTrace entry (getDst s) (chunkWidth true)) s (chunkAfter entry s true)

def EntryExpected : Prop :=
  ∀ base s, s.pc = base → s.status = .Running → HasImage base s.mem →
    s.mem.canRead (getCount s) 8 = true →
    Executes base [(base, some (getCount s, 8), none)] s
      ((s.writeReg64 .x1 (s.mem.read64 (getCount s))).setPC (site base 1))

def TailEntryExpected : Prop :=
  ∀ base s, s.pc = site base 1 → s.status = .Running → HasImage base s.mem →
    (getCount s).toNat < 8 →
    Executes base [(site base 1, none, none), (site base 2, none, none)] s
      ((s.setPState (comparison s)).setPC (site base 6))

def ReturnExpected : Prop :=
  ∀ base s, s.pc = site base 6 → s.status = .Running → HasImage base s.mem →
    getCount s = 0 →
    Executes base [(site base 6, none, none), (site base 10, none, none), (site base 11, none, none)] s
      ((s.writeReg64 .x0 0).setPC (s.readReg64 .lr))

def LoopReady (base : Address) (s : State) : Prop :=
  s.status = .Running ∧ HasImage base s.mem ∧
    (∀ i width, i + width ≤ (getCount s).toNat →
      s.mem.canWrite (address (getDst s) i) width = true) ∧
    (∀ i, i < (getCount s).toNat → ∀ j, j < words.length * 4 →
      address (getDst s) i ≠ address base j)

def ChunkBytesExpected : Prop :=
  ∀ s eight,
    (∀ j, j < chunkWidth eight →
      (chunkMemory s eight).read8 (address (getDst s) j) = 0) ∧
    (∀ p, (∀ j, j < chunkWidth eight → p ≠ address (getDst s) j) →
      (chunkMemory s eight).read8 p = s.mem.read8 p)

def Frame (s t : State) : Prop :=
  (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem } = s

def FrameCallExpected : Prop :=
  ∀ base s, s.pc = base → s.status = .Running → HasImage base s.mem →
    s.mem.canRead (getCount s) 8 = true →
    let count := s.mem.read64 (getCount s)
    (∀ i width, i + width ≤ count.toNat →
      s.mem.canWrite (address (getDst s) i) width = true) →
    (∀ i, i < count.toNat → ∀ j, j < words.length * 4 →
      address (getDst s) i ≠ address base j) →
    (getDst s).toNat + count.toNat ≤ 2^64 →
    let events := expectedTrace base (getDst s) (getCount s) count.toNat
    ∃ out, Executes base events s out ∧ events.length ≤ 4 * count.toNat + 6 ∧
      out.status = .Running ∧ out.pc = s.readReg64 .lr ∧ getDst out = 0 ∧
      Zeroed s.mem.read8 out.mem.read8 (getDst s) count.toNat ∧ Frame s out

end Quic.Zero.ARM64
