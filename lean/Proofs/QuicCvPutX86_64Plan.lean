import Expected.QuicCvPutX86_64
import Proofs.QuicCvPutPlan

namespace Quic.CvPut.X86_64

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def gate : List Site :=
  [⟨0,7,.size⟩,
   ⟨7,6,.pure⟩]

def common : List Site :=
  [⟨13,8,.store 8 8⟩,
   ⟨21,8,.store 16 8⟩,
   ⟨29,10,.pure⟩,
   ⟨39,4,.store 24 8⟩,
   ⟨43,4,.store 32 8⟩,
   ⟨47,4,.store 40 8⟩,
   ⟨51,4,.store 48 8⟩,
   ⟨55,4,.store 56 8⟩,
   ⟨59,4,.store 64 8⟩,
   ⟨63,4,.store 72 8⟩,
   ⟨67,4,.store 80 8⟩,
   ⟨71,10,.pure⟩,
   ⟨81,4,.store 88 8⟩,
   ⟨85,4,.role⟩,
   ⟨89,2,.pure⟩]

def serverPart : List Site :=
  [⟨91,10,.pure⟩,
   ⟨101,2,.pure⟩]

def clientPart : List Site :=
  [⟨103,10,.pure⟩]

def rest : List Site :=
  [⟨113,4,.store 96 8⟩,
   ⟨117,10,.pure⟩,
   ⟨127,4,.store 104 8⟩,
   ⟨131,10,.pure⟩,
   ⟨141,4,.store 112 8⟩,
   ⟨145,6,.store 120 2⟩,
   ⟨151,2,.pure⟩]

def turn (i : Nat) : List Site :=
  [⟨153,4,.digest i⟩,
   ⟨157,5,.store (122 + i) 1⟩,
   ⟨162,2,.pure⟩,
   ⟨164,3,.pure⟩,
   ⟨167,2,.pure⟩]

def finish : List Site :=
  [⟨169,2,.pure⟩,
   ⟨171,1,.pop⟩]

def reject : List Site :=
  [⟨172,5,.pure⟩,
   ⟨177,1,.pop⟩]

def loop : Nat → Nat → List Site
  | _,0 => []
  | i,n+1 => turn i ++ loop (i+1) n

def path (ok server : Bool) : List Site :=
  gate ++ if ok then common ++ (if server then serverPart else clientPart) ++ rest ++ loop 0 32 ++ finish
    else reject

def plan (k : Public) := events k (path (decide (requiredSize ≤ k.capacity)) k.server)

def allowed (s : Site) := decide (s.pc ∈ offsets ∧ s.width = width s.pc)

theorem planBounds (ok server : Bool) :
    (path ok server).all (Site.safe 178 8 ok) = true ∧ (path ok server).length ≤ 208 ∧
    (path ok server).all allowed = true := by
  cases ok <;> cases server <;> decide +kernel

end Quic.CvPut.X86_64
