import Expected.QuicTlsHashARM64Trace
import Models.AsmCrypto.ARM64Observation

namespace Quic.TlsHash.ARM64.Native
open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)

abbrev Addr := BitVec 64
def target (base delta : Addr) := base + 36 + delta
def entry (base delta : Addr) (s : State) := expectedCall base delta (savePrologue base s)
def countAt (s : State) := (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat

def inside (p a : Addr) (n : Nat) := a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n

def wrapper (base delta : Addr) : Program :=
  Program.ofWords base (words.set 9 (0x94000000 ||| ((delta >>> 2).setWidth 32 &&& 0x03ffffff))) [] noSyscalls

def Confined (b : Addr) (u : State) (body : List InstructionObservation) :=
  ∀ obs ∈ body,
    (∀ i < 4, inside (obs.pc + BitVec.ofNat 64 i) b 896) ∧
    (∀ a ∈ obs.accesses, ∀ i < a.bytes,
      let p := a.address + BitVec.ofNat 64 i
      if a.write then inside p (u.readReg64 .x1) 32 ∨ inside p (u.sp - 416) 416
      else (inside p (u.readReg64 .x0) 7464 ∨ inside p b 896) ∨
        inside p (u.readReg64 .x1) 32 ∨ inside p (u.sp - 416) 416) ∧
    (u.sp.toNat - 416 ≤ obs.sp.toNat ∧ obs.sp.toNat ≤ u.sp.toNat ∧
      u.sp.toNat - 416 ≤ obs.nextSP.toNat ∧ obs.nextSP.toNat ≤ u.sp.toNat ∧
      obs.sp.toNat % 16 = 0 ∧ obs.nextSP.toNat % 16 = 0)

structure Entry (base delta : Addr) (s : State) : Prop extends EntryConditions base delta s where
  wrapperLoaded : (wrapper base delta).CodeLoaded s.mem
  stack : 512 ≤ s.sp.toNat
  codeExtent : base.toNat + 68 ≤ 2^64
  shaExtent : (target base delta).toNat + 896 ≤ 2^64
  shaLoaded : (Crypto.ARM64.Imported.program (target base delta)).CodeLoaded s.mem
  shaStack : ∀ p, inside p (target base delta) 896 → ¬ inside p (s.sp - 512) 512
  shaDigest : ∀ p, inside p (target base delta) 896 → ¬ inside p (s.readReg64 .x0 + 616) 32
  inputRead : ∀ p, inside p (s.readReg64 .x0 + 704) 7464 → s.mem.canRead p 1 = true
  stackRead : ∀ p, inside p (s.sp - 512) 416 → s.mem.canRead p 1 = true
  stackWrite : ∀ p, inside p (s.sp - 512) 416 → s.mem.canWrite p 1 = true
  outputWrite : ∀ p, inside p (s.readReg64 .x0 + 616) 32 → s.mem.canWrite p 1 = true

inductive Fetched (base : Addr) : State → List InstructionObservation → State → Prop where
  | done (s) : Fetched base s [] s
  | next {s t i tail}
      (live : s.status = .Running)
      (fetched : (Crypto.ARM64.Imported.program base).fetchMem s.mem s.pc = some i)
      (rest : Fetched base ((Crypto.ARM64.Imported.program base).evalInst i s) tail t) :
      Fetched base s (instructionObservation i s :: tail) t

def Public (a b : State) := PublicEquivalent a b ∧ countAt a = countAt b

def budget (n : Nat) := 512 + 4000 * ((n+8)/64+1)

def Run (base delta : Addr) (s : State) (pre : List Observation)
    (body : List InstructionObservation) (post : List Observation) : Prop :=
  ∃ t, ObservedReplay (program base) s pre (entry base delta s) ∧ pre.length = 10 ∧
    Confined (target base delta) (entry base delta s) body ∧
    Fetched (target base delta) (entry base delta s) body t ∧
    Crypto.ARM64.Imported.runToReturn (Crypto.ARM64.Imported.program (target base delta))
      (budget (countAt s)) (entry base delta s) = some t ∧ body.length ≤ budget (countAt s) ∧
    ObservedReplay (program base) t post (restoreFull base t) ∧ post.length = 7 ∧
    CallerOutcome base delta (fun a b => a = entry base delta s ∧ b = t) s

def EqualAt (base delta : Addr) : Prop :=
  ∀ a b, Entry base delta a → Entry base delta b → Public a b →
    ∃ pre body post, Run base delta a pre body post ∧ Run base delta b pre body post

end Quic.TlsHash.ARM64.Native
