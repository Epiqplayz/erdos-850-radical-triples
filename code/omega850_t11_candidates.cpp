// Author: Nawaf Mujtaba (Project OMEGA-850)
#include <iostream>
#include <map>
#include <vector>
#include <utility>
using namespace std;

map<long long,int> factor(long long n) {
    map<long long,int> f;
    for (long long p=2; p <= n/p; p=(p==2 ? 3 : p+2)) {
        while (n%p==0) { ++f[p]; n/=p; }
    }
    if (n>1) ++f[n];
    return f;
}

int omega(long long n) { return (int)factor(n).size(); }

int main() {
    int count=0;
    for (long long k=100; k<=180; ++k) {
        long long c=2*k+1;
        auto fk=factor(k-1), fc=factor(c);
        vector<long long> eligible;
        for (auto [p,e] : fk) {
            if (e!=2) continue;
            int vc=fc.count(p) ? fc[p] : 0;
            long long residual=c;
            for (int j=0; j<vc; ++j) residual/=p;
            if (omega(residual)>=2) eligible.push_back(p);
        }
        if (!eligible.empty()) {
            ++count;
            cout << k << " k-1=";
            for (auto [p,e] : fk) cout << p << "^" << e << "*";
            cout << " c=";
            for (auto [p,e] : fc) cout << p << "^" << e << "*";
            cout << " eligible=";
            for (auto p : eligible) cout << p << ",";
            cout << "\n";
        }
    }
    cout << "COUNT " << count << "\n";
}
